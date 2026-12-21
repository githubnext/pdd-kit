export type ArrayDeclaration = {
  library: boolean;
  nodeCompatibility: boolean;
  emptyExtension: boolean;
  onlyAt: boolean;
};

export function allowsArrayDeclaration(declaration: ArrayDeclaration, libraryAt: boolean): boolean {
  // Outside the library, only Node's empty extension duplicating the library's at method is allowed
  //@ ensures \result <==> (declaration.library || (libraryAt && declaration.nodeCompatibility && declaration.emptyExtension && declaration.onlyAt))
  return declaration.library || (libraryAt && declaration.nodeCompatibility && declaration.emptyExtension && declaration.onlyAt);
}

export function allowsArrayIndex(libraryIndex: boolean, libraryAt: boolean, declarations: readonly ArrayDeclaration[]): boolean {
  //@ type i nat
  // A library index needs a library declaration and every other declaration must be compatible
  //@ ensures \result <==> (libraryIndex && exists(k: nat, k < declarations.length && declarations[k].library) && forall(k: nat, k < declarations.length ==> declarations[k].library || (libraryAt && declarations[k].nodeCompatibility && declarations[k].emptyExtension && declarations[k].onlyAt)))
  let fromLibrary = false;
  let compatible = true;
  let i = 0;
  while (compatible && i < declarations.length) {
    //@ invariant i <= declarations.length
    //@ invariant fromLibrary <==> exists(k: nat, k < i && declarations[k].library)
    //@ invariant compatible <==> forall(k: nat, k < i ==> declarations[k].library || (libraryAt && declarations[k].nodeCompatibility && declarations[k].emptyExtension && declarations[k].onlyAt))
    //@ decreases declarations.length - i
    const declaration = declarations[i]!;
    fromLibrary = fromLibrary || declaration.library;
    compatible = allowsArrayDeclaration(declaration, libraryAt);
    i++;
  }
  return libraryIndex && fromLibrary && compatible;
}
