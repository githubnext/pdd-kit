/** The LLVM major version the pinned PAL builds with: its build.rs asks `llvm-config-23` and `clang++-23` first. */
export const palLlvmMajor = 23;

/** The folder, under PAL's git-ignored target/, of links that give PAL's build `clang`, `clang++` and `llvm-config` from that one LLVM. */
export const palLlvmLinks = `llvm-${palLlvmMajor}-bin`;

/** Clang and the LLVM and libclang development packages PAL builds and links against, as apt names them. */
export const palLlvmPackages = `clang-${palLlvmMajor} llvm-${palLlvmMajor}-dev libclang-${palLlvmMajor}-dev libclang-cpp${palLlvmMajor}-dev`;

/**
 * A shell command that exits 0 when PAL's LLVM is here and works, as PAL's build uses it: clang++-23 compiles a C++
 * program against Clang's headers and links it with libclang-cpp and LLVM's libraries, all where llvm-config-23 says
 * they are, and it runs and names Clang 23. It asks no package database, which a sandbox may have none of: what it runs
 * is all under /usr. PAL's install stops at it when it passes.
 */
export const palLlvmReady = [
    "( w=$(mktemp -d) && trap 'rm -rf \"$w\"' EXIT",
    "printf '%s\\n' '#include <clang/Basic/Version.h>' '#include <cstdio>' 'int main() { std::puts(clang::getClangFullVersion().c_str()); }' > \"$w/p.cpp\"",
    `l=$(llvm-config-${palLlvmMajor} --libdir) && clang++-${palLlvmMajor} $(llvm-config-${palLlvmMajor} --cxxflags) "$w/p.cpp" -o "$w/p" $(llvm-config-${palLlvmMajor} --ldflags) -lclang-cpp $(llvm-config-${palLlvmMajor} --libs) -Wl,-rpath,"$l"`,
    `"$w/p" | grep -q "clang version ${palLlvmMajor}\\." )`,
].join(" && ");
