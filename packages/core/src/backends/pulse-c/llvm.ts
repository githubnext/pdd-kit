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

/**
 * LLVM's apt signing key, which pulse-c's install adds apt.llvm.org's archive of Clang 23 with when the distribution has
 * none: the install refuses a key without this SHA-256 before anything runs as root, and apt then checks every package
 * from that archive against it. The key is apt.llvm.org's since 2013, fingerprint 6084F3CF814B57C1CF12EFD515CF4D18AF4F7421.
 * The install's shell line names both values, and a test holds it to these.
 */
export const palLlvmAptKey = { url: "https://apt.llvm.org/llvm-snapshot.gpg.key", sha256: "8b2a587ffd672c4687e7581dad4b2f6c1bb2ad6b480cd9771ba2ff48e0b8c75d" } as const;

/**
 * Intel macOS's LLVM for the tool set's PAL build. Homebrew builds no LLVM for Intel macOS, so that build installs
 * conda-forge's packages of it with micromamba, from exactly these files: llvmdev, clangdev and libclang-cpp 23.1.7 for
 * osx-64, and every package they depend on, as conda-forge's solver chose them. Each file, micromamba too, must have its
 * SHA-256 before anything is installed, and micromamba installs them from those files with no network, so the build
 * resolves no version. `license` is the package's own, as conda-forge records it; the archive carries the license files
 * of each package it bundles a file of.
 *
 * `sources` is the exact source of each package under the LGPL (or GPL) that the archive bundles a file of, which the tool
 * set release carries unchanged as `file`, so a person can rebuild that library and put it in place of the bundled one.
 * libiconv's is GNU's release the package was built from, and conda-forge's recipe with its patch at the feedstock commit
 * the package records (info/recipe/meta.yaml, extra.sha). The build stops on a bundled LGPL or GPL package with no source here.
 */
export const palLlvmDarwinX64 = {
    micromamba: { version: "2.10.0-0", url: "https://github.com/mamba-org/micromamba-releases/releases/download/2.10.0-0/micromamba-osx-64", sha256: "8421462a1ef1df9f7acd114f9e2a24c1332ce4f4e29f44465b4acb44e2755172" },
    sources: [
        { package: "libiconv", file: "libiconv-1.18.tar.gz", url: "https://ftp.gnu.org/pub/gnu/libiconv/libiconv-1.18.tar.gz", sha256: "3b08f5f4f9b4eb82f151a7040bfd6fe6c6fb922efe4b1659c66ea933276965e8" },
        { package: "libiconv", file: "libiconv-feedstock-c7fdcb1b68d6579a08d0c5dc5f34cbbf38780538.tar.gz", url: "https://github.com/conda-forge/libiconv-feedstock/archive/c7fdcb1b68d6579a08d0c5dc5f34cbbf38780538.tar.gz", sha256: "2b622d73b331f3129445323170d2d0c9b8a4779ad0325916b19fde143f65cd22" },
    ],
    packages: [
        { url: "https://conda.anaconda.org/conda-forge/noarch/ca-certificates-2026.11.20-hbd8a1cb_0.conda", sha256: "8c104262bf331b14478e36c6cedd63b558d4b7ff96f218742a91878353edeed1", license: "ISC" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/cctools-1030.6.3-llvm23_1_h254e556_7.conda", sha256: "9c667b107eba99f8d6a4cfe352b949996a97e1c79d75710af33977c1262ab61e", license: "APSL-2.0" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/cctools_impl_osx-64-1030.6.3-llvm23_1_h3bd330e_7.conda", sha256: "c79ab3e17cdf217578aed2ce4d46dc87cd8849569fd238b37b59d595aab1f00c", license: "APSL-2.0" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-23.1.7-default_cfg_ha5e5293_0.conda", sha256: "91ca8b88f902bf7dcfb2eeb2baf34452511a7e8b290d0b222610ad7a75cd6bcc", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-23-23.1.7-default_h6e98e1d_0.conda", sha256: "179898b17c8d70154b82a7fa08767ed825e593c90ccfef3ef07bda13aeadde04", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-format-23.1.7-default_h9ad4aa9_0.conda", sha256: "768bff8d2234d2905d3eca4b72ea7acaeeaf7c2bc76d265da5c5351cd71a19b2", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-format-23-23.1.7-default_h1cff6ea_0.conda", sha256: "e79d6b1de012aa8ca0790e5dd2e6c3a781451452f28cc3200ca7b76aef7ea30b", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-scan-deps-23.1.7-default_h1cff6ea_0.conda", sha256: "510b52d987c0da06700f24cd0b28b894ba23d7ce55aae8d2ea4c8ab8e269bdf2", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang-tools-23.1.7-default_h23dbcb8_0.conda", sha256: "7e277b38fa3cbddd66e549ed31e3fa689592f362589f453571a3c4d02ba59037", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clang_impl_osx-64-23.1.7-default_h1cff6ea_0.conda", sha256: "80859f9beecc6612c873f860a827ea0d3d28b335ec81ff5a2bd0d4d24bb1488a", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clangdev-23.1.7-default_h17ce2c0_0.conda", sha256: "305f2f00a06b3be0e4bcc25c7c7006df0116201e49cbd6e305f076a22b554cef", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clangxx-23.1.7-default_cfg_h08c323f_0.conda", sha256: "50c088ab7ba22925a843cc82529b3529b68b37ab0023af93d8a85b78c610bbe2", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/clangxx_impl_osx-64-23.1.7-default_h8a146a1_0.conda", sha256: "6f45d804034765c26b89ffe0ebd804cf06213ae6ea14ed4dd29bf958b481b0c4", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/compiler-rt-23.1.7-h694c41f_1.conda", sha256: "c0ade58f26caa13bf560ca03b1ea5114fde862ae568194ee0df74a546f6334a5", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/compiler-rt23-23.1.7-h6158462_1.conda", sha256: "622d47d0e79cf847b830b959c93d8f31ab828fda9f994ea6ccabc00ba43416fb", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/noarch/compiler-rt23_osx-64-23.1.7-h8510e58_1.conda", sha256: "ebda6fd2e4c1c0d33ace28c4ed37a608ae468091c6f65fcb62ff0cacc45cb2c7", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/noarch/compiler-rt_osx-64-23.1.7-h694c41f_1.conda", sha256: "430f44ec6a90885311a33a2edb72a41dfb88dd208f24424fe2bff6bc2a78f400", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/icu-79.1-py314h75928e5_0.conda", sha256: "7fa4934226d42b1afb09734dc6269b1e03d15693568fbdc672e95e67e3bb24b9", license: "MIT" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/ld64-956.6-llvm23_1_h0b736ef_7.conda", sha256: "4161da3ac2880179f9cb5e103824f8cced704499937bc689d605c5d33bf55aa1", license: "APSL-2.0" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/ld64_osx-64-956.6-llvm23_1_h484b24f_7.conda", sha256: "f90253846de7b7e6d9871bffdf9d86e3d0ef166a5f784c935c036caffc5f6222", license: "APSL-2.0" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libclang-23.1.7-default_h2aa76a4_0.conda", sha256: "ac89de7243fd78dc3be7aedecb3bc2bee5de541cd8dce8e8d80a59a51744a56b", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libclang-cpp-23.1.7-default_h6e98e1d_0.conda", sha256: "f8afe0bdcb365e1ad834d970aed5d084592f9251ff62547ecba3956186a0f51e", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libclang-cpp23.1-23.1.7-default_h1cff6ea_0.conda", sha256: "41f7c7490a0b35583d245dd18691a8ca4c81faff8d03e7f4d38597688456a5d1", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libclang13-23.1.7-default_h6e98e1d_0.conda", sha256: "585bc0d24249ac43a6c8fbc9115c43790aca2bc8031d65684914c36e01189bb0", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libcompiler-rt-23.1.7-h6158462_1.conda", sha256: "68aa71f7a1c70a57f1c2c06e7b66cb39560940378dd298f52c131266f837c0f2", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libcxx-23.1.7-h88b51c2_0.conda", sha256: "6c6399d61bc61263ef82a345d2672e3a03745d94d2d5dea3e3a1df2e3baae772", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libcxx-devel-23.1.7-h7c275be_0.conda", sha256: "ac7af057a83dae61e6ae5cb606fff40e55b87e4e7aa9581ad7f51c4c2bf117c4", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/noarch/libcxx-headers-23.1.7-h707e725_0.conda", sha256: "bd09a8f9f991c63823d58bca20acef2de8d129799aaa78a97fb4436ff8344605", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libiconv-1.18-h4ae439b_3.conda", sha256: "2389e03a58ed0f5e8f2469eb4d4ba80d0af378b38854ae5eee65e5b641244082", license: "LGPL-2.1-only" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libllvm23-23.1.7-h982e2a9_0.conda", sha256: "e6426a5b7fa5c3f1b1f4cd6ef25319a6d980b5fbc64440a8170c2f84a608abae", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/liblzma-5.8.5-ha1762fc_0.conda", sha256: "f3239ace7b17f953b8e736d20e3c0f6ca6cd560bbcd75f9f37c96c9c4b97ff4f", license: "0BSD" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libsigtool-0.1.3-h52da363_2.conda", sha256: "1e8081c902412814a76ab9e06a361eff803fa4e6408934217913734bd1ef88ee", license: "MIT" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libxml2-2.15.4-h10ed765_2.conda", sha256: "3acf83af93c57310487df479618bc0ba9ea6a9cd028f43081a4293aff00e1012", license: "MIT" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libxml2-16-2.15.4-h80a421c_2.conda", sha256: "5aec985f2a46eee0293a8dcfb0432d2b52962cf713341268e838dc50a915eba6", license: "MIT" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/libzlib-1.3.2-ha1762fc_4.conda", sha256: "6251fd09aed83011533d5ad3aa5ea3734a4f6bf930284129bc95c7963cb45e05", license: "Zlib" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/llvm-openmp-23.1.7-h6158462_0.conda", sha256: "127c799086f485fb6d742cd15d6c0645b490d5ceb49da0a007a6822578f38fc1", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/llvm-tools-23.1.7-h6158462_0.conda", sha256: "18c075399f50f92734123b814421e4db7ac04107d212f9641335f1ec4a8eb726", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/llvm-tools-23-23.1.7-h58952bc_0.conda", sha256: "48f6584d3a9090726fc4c6b8e3fbf53c6b86d7d9aa4bd565bc6965c0c22de137", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/llvmdev-23.1.7-h58952bc_0.conda", sha256: "67f5cdded6cf5704bcfd1ced27f6a0bc6eece78fc16d070b3c00faed70ddbf6e", license: "Apache-2.0 WITH LLVM-exception" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/ncurses-6.6-hcc0dc9a_1.conda", sha256: "12c1d676b9a0e8109b576672519312c5428308f3f3d7706f8717e2f536d5d9e7", license: "X11 AND BSD-3-Clause" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/openssl-4.1.1-hcf23c39_0.conda", sha256: "7f11bd831882c7e82fa80319803db6cf2999c54defda2f347a0c1c5bfadb8727", license: "Apache-2.0" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/sigtool-codesign-0.1.3-h52da363_2.conda", sha256: "5bbf88e8e0534cd76dce7e78723fbb5c06d9d769239837fb48aaf1407b1f9515", license: "MIT" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/tapi-1600.0.11.8-h44950e2_4.conda", sha256: "045e62838ec78ad75974552ebeeccbee5a4a843272da47c7a67e99fd9cc25d8d", license: "NCSA" },
        { url: "https://conda.anaconda.org/conda-forge/osx-64/zstd-1.6.0-h7710f1d_0.conda", sha256: "d56bf285212f994bd5a5dada92a97a417b4f8c5effdf0e4039c54ad6d57b6b06", license: "BSD-3-Clause" },
    ],
} as const;
