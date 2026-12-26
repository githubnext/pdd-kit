//! Macros that write impls whose tokens stand where the source wrote other ones, so that a place says nothing of which
//! impl is there. Each keeps the attributes it is handed, the trust account's marks among them, where its name says.
use proc_macro::{Delimiter, Group, Span, TokenStream, TokenTree};

/// `tokens` with every token, at any depth, at `span`.
fn placed(tokens: TokenStream, span: Span) -> TokenStream {
    tokens.into_iter().map(|token| {
        let mut token = match token {
            TokenTree::Group(group) => Group::new(group.delimiter(), placed(group.stream(), span)).into(),
            other => other,
        };
        token.set_span(span);
        token
    }).collect()
}

/// An item's attributes, and the rest of it.
fn split(item: TokenStream) -> (TokenStream, Vec<TokenTree>) {
    let mut rest: Vec<TokenTree> = item.into_iter().collect();
    let mut attributes = Vec::new();
    while matches!(&rest[0], TokenTree::Punct(hash) if hash.as_char() == '#') {
        attributes.extend(rest.drain(..2));
    }
    (attributes.into_iter().collect(), rest)
}

/// The verified impl `head`, a trait and its arguments, such as `Tag<u16> for T`: in `verus!`, its `impl` and its body where those of `original` are.
fn verified(head: TokenStream, original: &[TokenTree]) -> TokenStream {
    let start = original[0].span();
    let body = original.last().unwrap().span();
    let method: TokenStream = "{ fn f(&self) -> (r: u64) { 4 } }".parse().unwrap();
    let mut whole: TokenStream = placed("impl".parse().unwrap(), start);
    whole.extend(head);
    let inner = match original.last().unwrap() {
        TokenTree::Group(group) => group.stream().into_iter().next().map_or(body, |token| token.span()),
        _ => body,
    };
    whole.extend(placed(method, inner));
    let mut out: TokenStream = "::vstd::prelude::verus!".parse().unwrap();
    out.extend([TokenTree::from(Group::new(Delimiter::Brace, whole))]);
    out
}

/// The item as it is.
#[proc_macro_attribute]
pub fn same(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// The item, then a verified impl of `head` in its place, with no attribute.
#[proc_macro_attribute]
pub fn also(head: TokenStream, item: TokenStream) -> TokenStream {
    let (_, original) = split(item.clone());
    [item, verified(head, &original)].into_iter().collect()
}

/// The item, then in its place an impl of `head` that only the verifier compiles, with a spec function alone.
#[proc_macro_attribute]
pub fn ghost(head: TokenStream, item: TokenStream) -> TokenStream {
    let start = split(item.clone()).1[0].span();
    [item, ghost_twin(head, start)].into_iter().collect()
}

/// The same with that impl where the item ends, which is where the next one starts when nothing is between them.
#[proc_macro_attribute]
pub fn ghost_next(head: TokenStream, item: TokenStream) -> TokenStream {
    let end = item.clone().into_iter().last().unwrap().span().end();
    [item, ghost_twin(head, end)].into_iter().collect()
}

fn ghost_twin(head: TokenStream, start: Span) -> TokenStream {
    let mut whole: TokenStream = placed("impl".parse().unwrap(), start);
    whole.extend(head);
    whole.extend(placed("{ open spec fn s(&self) -> bool { true } }".parse().unwrap(), start));
    let mut twin: TokenStream = "#[cfg(verus_keep_ghost)] ::vstd::prelude::verus!".parse().unwrap();
    twin.extend([TokenTree::from(Group::new(Delimiter::Brace, whole))]);
    twin
}

/// The item without its attributes, then a verified impl of `head` in its place, which has them.
#[proc_macro_attribute]
pub fn trade(head: TokenStream, item: TokenStream) -> TokenStream {
    let (attributes, original) = split(item);
    let copy = verified(head, &original);
    let mut marked = Vec::new();
    for token in copy {
        marked.push(match token {
            TokenTree::Group(group) => {
                let mut inner = attributes.clone();
                inner.extend(group.stream());
                Group::new(group.delimiter(), inner).into()
            }
            other => other,
        });
    }
    original.into_iter().chain(marked).collect()
}

/// A verified impl of `head` in place of the item, which is gone.
#[proc_macro_attribute]
pub fn instead(head: TokenStream, item: TokenStream) -> TokenStream {
    let (attributes, original) = split(item);
    let copy = verified(head, &original);
    copy.into_iter().map(|token| match token {
        TokenTree::Group(group) => {
            let mut inner = attributes.clone();
            inner.extend(group.stream());
            Group::new(group.delimiter(), inner).into()
        }
        other => other,
    }).collect()
}

/// `also!(head; item)`: what `#[also(head)]` writes for the item.
#[proc_macro]
pub fn also_call(input: TokenStream) -> TokenStream {
    let mut head = Vec::new();
    let mut tokens = input.into_iter();
    for token in tokens.by_ref() {
        if matches!(&token, TokenTree::Punct(end) if end.as_char() == ';') {
            break;
        }
        head.push(token);
    }
    also(head.into_iter().collect(), tokens.collect())
}

/// The impls of a module, each with its attributes, and with its tokens where the next impl's are.
#[proc_macro_attribute]
pub fn shift(_: TokenStream, item: TokenStream) -> TokenStream {
    let mut tokens: Vec<TokenTree> = item.into_iter().collect();
    let Some(TokenTree::Group(body)) = tokens.pop() else { panic!("a module with a body") };
    let mut items: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for token in body.stream() {
        let ends = matches!(&token, TokenTree::Group(group) if group.delimiter() == Delimiter::Brace) || matches!(&token, TokenTree::Punct(end) if end.as_char() == ';');
        items.last_mut().unwrap().push(token);
        if ends {
            items.push(Vec::new());
        }
    }
    items.pop();
    let is_impl = |item: &[TokenTree]| matches!(&split(item.iter().cloned().collect()).1[0], TokenTree::Ident(word) if word.to_string() == "impl");
    let places: Vec<(Span, Span)> = items.iter().filter(|item| is_impl(item)).map(|item| {
        let rest = split(item.iter().cloned().collect()).1;
        let Some(TokenTree::Group(body)) = rest.last() else { panic!("an impl with a body") };
        (rest[0].span(), body.stream().into_iter().next().unwrap().span())
    }).collect();
    let mut written = 0;
    let mut out = TokenStream::new();
    for item in items {
        if !is_impl(&item) {
            out.extend(item);
            continue;
        }
        written += 1;
        let (start, inside) = places[written % places.len()];
        let (attributes, mut rest) = split(item.into_iter().collect());
        rest[0].set_span(start);
        if let Some(TokenTree::Group(body)) = rest.pop() {
            rest.push(Group::new(body.delimiter(), placed(body.stream(), inside)).into());
        }
        out.extend(attributes);
        out.extend(rest);
    }
    let mut group = Group::new(body.delimiter(), out);
    group.set_span(body.span());
    tokens.push(group.into());
    tokens.into_iter().collect()
}

/// The item, in `verus!` when a library is built and as it is in a binary.
#[proc_macro_attribute]
pub fn verified_in_library(_: TokenStream, item: TokenStream) -> TokenStream {
    if std::env::var("CARGO_BIN_NAME").is_ok() {
        return item;
    }
    let mut out: TokenStream = "::vstd::prelude::verus!".parse().unwrap();
    out.extend([TokenTree::from(Group::new(Delimiter::Brace, item))]);
    out
}
