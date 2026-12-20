import type { Platform } from "./install.ts";

export const verifierRelease = {"tag":"tools-2026.12.20","commit":"6f0c5da20ac9eaeaa48e01df71223b0bf02fa032","sha256":"6f596d2f7fe61366f6cfa571579a2e45c80ae48b85113312f2b2ceb9873cb2bd"} as const;

export type VerifierPin = {
  tool: string;
  version: string;
  platform: Platform | null;
  alias?: Platform;
  file: string;
  sha256: string;
  glibc?: Partial<Record<Platform, string>>;
  part?: number;
  parts?: number;
};

export const verifierPins: readonly VerifierPin[] = [
  {"tool":"apalache","version":"0.63.0","platform":null,"file":"apalache-0.63.0.zip","sha256":"520fea1674fd7b9182310b720e659e7d1ef1c0f5de830afb6b1860d82c243d96","glibc":{"linux-arm64":"2.34","linux-x64":"2.34"}},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"darwin-arm64","file":"dotnet-runtime-10.0.16-darwin-arm64.zip","sha256":"eb0fb667000658f7d9b95eaa9b23ad105daa3f1caba716b975984c4287101db8"},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"darwin-x64","file":"dotnet-runtime-10.0.16-darwin-x64.zip","sha256":"7c632beee7d98c14916e49c2e548e90165828ef32ce4b56f5ce0aff099de3602"},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"linux-arm64","file":"dotnet-runtime-10.0.16-linux-arm64.zip","sha256":"860c404f4f5196f561cb428defbe0eca743058e38b8059df19bae194bc736fbf","glibc":{"linux-arm64":"2.27"}},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"linux-x64","file":"dotnet-runtime-10.0.16-linux-x64.zip","sha256":"0cdd236cfb46a8efe9cec422bbf53a96006b0c95db01f9cc496581213c6129a7","glibc":{"linux-x64":"2.27"}},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"win32-arm64","file":"dotnet-runtime-10.0.16-win32-arm64.zip","sha256":"461c200c96a29c8ce2c75f15c881248de7254d4a981cd40df349eea3b8e7b4dd"},
  {"tool":"dotnet-runtime","version":"10.0.16","platform":"win32-x64","file":"dotnet-runtime-10.0.16-win32-x64.zip","sha256":"6eeb1e4919c151b0bfd0fcf246642f2aea9dd27e9f0fb04009619f88db5c73f8"},
  {"tool":"fstar","version":"2026.10.25","platform":"darwin-arm64","file":"fstar-2026.10.25-darwin-arm64.zip","sha256":"a32ab3ab6e80e5db832efbea3e88cec5fbc9fdd95beb75c4f32e272adce192b4"},
  {"tool":"fstar","version":"2026.10.25","platform":"darwin-x64","file":"fstar-2026.10.25-darwin-x64.zip","sha256":"e8f7ff6af460a2ea94ec02fc09b7046c9c3e3a3b91129be7ff57cb20be38bfc1"},
  {"tool":"fstar","version":"2026.10.25","platform":"linux-arm64","file":"fstar-2026.10.25-linux-arm64.zip","sha256":"9fd0a7fda91c9d642fe857138939ef86881660e74354bd69b14f7f01ac7b3f4f","glibc":{"linux-arm64":"2.38"}},
  {"tool":"fstar","version":"2026.10.25","platform":"linux-x64","file":"fstar-2026.10.25-linux-x64.zip","sha256":"54a2a44b1633aef7c3072d904569efc8ff99f876f2dbd23bfbdce1473b0ea863","glibc":{"linux-x64":"2.35"}},
  {"tool":"fstar","version":"2026.10.25","platform":"win32-arm64","alias":"win32-x64","file":"fstar-2026.10.25-win32-x64.zip","sha256":"def8758449954b368ae28c3150e88e606db0d548abc4f567fbadb626adb34fd0"},
  {"tool":"fstar","version":"2026.10.25","platform":"win32-x64","file":"fstar-2026.10.25-win32-x64.zip","sha256":"def8758449954b368ae28c3150e88e606db0d548abc4f567fbadb626adb34fd0"},
  {"tool":"fstar","version":"c095e34473bef93c632c80b6db7111b3075626c8","platform":"darwin-arm64","file":"fstar-c095e34473bef93c632c80b6db7111b3075626c8-darwin-arm64.zip","sha256":"4beaaceb98d9dfb4be18f6f0850ee6bf7c8988fc94218374a25f82e688357750"},
  {"tool":"fstar","version":"c095e34473bef93c632c80b6db7111b3075626c8","platform":"darwin-x64","file":"fstar-c095e34473bef93c632c80b6db7111b3075626c8-darwin-x64.zip","sha256":"11a670a0ebb20ee3f902c2eb45be34b6359cfc2b4d36210e855c4a231fcac70f"},
  {"tool":"fstar","version":"c095e34473bef93c632c80b6db7111b3075626c8","platform":"linux-arm64","file":"fstar-c095e34473bef93c632c80b6db7111b3075626c8-linux-arm64.zip","sha256":"71d115a431e32d54cbed91f60cf7f6ffbd8d0d271c702ee2e5993bf1eaca011a","glibc":{"linux-arm64":"2.38"}},
  {"tool":"fstar","version":"c095e34473bef93c632c80b6db7111b3075626c8","platform":"linux-x64","file":"fstar-c095e34473bef93c632c80b6db7111b3075626c8-linux-x64.zip","sha256":"fe7a582dd1f2ae5e6f0f80f63378efe8a4c6b88300abc7f8c9361e0a97e18bc1","glibc":{"linux-x64":"2.35"}},
  {"tool":"gobra","version":"baa53cceb32035d0edf36bad9f132a92a16d8d06","platform":null,"file":"gobra-baa53cceb32035d0edf36bad9f132a92a16d8d06.zip","sha256":"76cf1c40e920262198a3ecb078f574e313abbfa49e2933f58481e65a04ddd309","glibc":{"linux-arm64":"2.17","linux-x64":"2.4"}},
  {"tool":"gobra-z3","version":"4.16.0","platform":"darwin-arm64","file":"gobra-z3-4.16.0-darwin-arm64.zip","sha256":"18f754c0d9ac35df8ec7c9029afc3b8442c26092e20a334ebd06b2e5188438f9"},
  {"tool":"gobra-z3","version":"4.16.0","platform":"darwin-x64","file":"gobra-z3-4.16.0-darwin-x64.zip","sha256":"b4e01f40463ce8ceb03bfdd6f36bd78ac37697d04e013d39f7ef78de8143f8c1"},
  {"tool":"gobra-z3","version":"4.16.0","platform":"linux-arm64","file":"gobra-z3-4.16.0-linux-arm64.zip","sha256":"d978305531d95c4a689ff6eb8debbacab8b869edb902ad2b2c0bba351631186f","glibc":{"linux-arm64":"2.38"}},
  {"tool":"gobra-z3","version":"4.16.0","platform":"linux-x64","file":"gobra-z3-4.16.0-linux-x64.zip","sha256":"a3105183200ec15a98b7e2878db45bf054006a591765ade71ce53d9c8b32e350","glibc":{"linux-x64":"2.38"}},
  {"tool":"gobra-z3","version":"4.16.0","platform":"win32-arm64","alias":"win32-x64","file":"gobra-z3-4.16.0-win32-x64.zip","sha256":"4d2290cddb450398dd8c0bcece21c55866e98569bbae94604f8dd3ff92118fca"},
  {"tool":"gobra-z3","version":"4.16.0","platform":"win32-x64","file":"gobra-z3-4.16.0-win32-x64.zip","sha256":"4d2290cddb450398dd8c0bcece21c55866e98569bbae94604f8dd3ff92118fca"},
  {"tool":"lean","version":"4.34.0","platform":"darwin-arm64","file":"lean-4.34.0-darwin-arm64.zip","sha256":"235eb0128bfcfd41652f8ed2c814ad1ed8051469d0ad7004db208d993230883d"},
  {"tool":"lean","version":"4.34.0","platform":"darwin-x64","file":"lean-4.34.0-darwin-x64.zip","sha256":"2261b64275ac3795bd94afc19a64d5a0a4af20a1717219d8daa11a48614d692f"},
  {"tool":"lean","version":"4.34.0","platform":"linux-arm64","file":"lean-4.34.0-linux-arm64.zip","sha256":"50debc3ca54555af5001e51f64d812e40cc600d5c4c95118b6973d74f97e444e","glibc":{"linux-arm64":"2.29"}},
  {"tool":"lean","version":"4.34.0","platform":"linux-x64","file":"lean-4.34.0-linux-x64.zip","sha256":"0de1ba2b2a2f9bbb91eb640521376b57cdf62c388864493ea0b3a89d9b1e14bc","glibc":{"linux-x64":"2.29"}},
  {"tool":"lean","version":"4.34.0","platform":"win32-arm64","alias":"win32-x64","file":"lean-4.34.0-win32-x64.zip","sha256":"dca773c1a584ee5e6101b5085870f4aad7db309bf8a7f5899bc8aa2754407694"},
  {"tool":"lean","version":"4.34.0","platform":"win32-x64","file":"lean-4.34.0-win32-x64.zip","sha256":"dca773c1a584ee5e6101b5085870f4aad7db309bf8a7f5899bc8aa2754407694"},
  {"tool":"lemmascript","version":"0.6.19","platform":"darwin-arm64","file":"lemmascript-0.6.19-darwin-arm64.zip","sha256":"e0eb9d5e861df6ee56010bbf2f269e23a9897ba78d1cc5118442359c51a5686e"},
  {"tool":"lemmascript","version":"0.6.19","platform":"darwin-x64","file":"lemmascript-0.6.19-darwin-x64.zip","sha256":"7e09bdceb6b84c17ae55a19626276088d264c3b92bb7c8c82849077bad4179fe"},
  {"tool":"lemmascript","version":"0.6.19","platform":"linux-arm64","file":"lemmascript-0.6.19-linux-arm64.zip","sha256":"97633bcd0c1349746247701bb902dbab1e9463e3c82d0cb86a59968d7e9fd04a"},
  {"tool":"lemmascript","version":"0.6.19","platform":"linux-x64","file":"lemmascript-0.6.19-linux-x64.zip","sha256":"4ae6a5d93cd9ed2eb79f32b9d881482c4b6dcfb16a4985b487ee8cfeaddc0d0f"},
  {"tool":"lemmascript","version":"0.6.19","platform":"win32-arm64","alias":"win32-x64","file":"lemmascript-0.6.19-win32-x64.zip","sha256":"703f8b8b2a797b0e7be3c99303983176992b0c451ba1875ee5e46c154b50189f"},
  {"tool":"lemmascript","version":"0.6.19","platform":"win32-x64","file":"lemmascript-0.6.19-win32-x64.zip","sha256":"703f8b8b2a797b0e7be3c99303983176992b0c451ba1875ee5e46c154b50189f"},
  {"tool":"lemmascript-lake","version":"b360450d23a5b82be14dd40a7e6d861cc537b5b0","platform":null,"file":"lemmascript-lake-b360450d23a5b82be14dd40a7e6d861cc537b5b0.part1.zip","sha256":"85dbbf154eba94400b756c29fae7d05679cc6ea66d370c9be1b02074a4001a7a","part":1,"parts":1},
  {"tool":"pal","version":"5bff9b42a0fce69d8b991746b64f40ce8830725f","platform":"darwin-arm64","file":"pal-5bff9b42a0fce69d8b991746b64f40ce8830725f-darwin-arm64.zip","sha256":"bee0b851c72c9c1b0be357ab9de4f6c6f65f7eccd68b03be119addfddcd026c2"},
  {"tool":"pal","version":"5bff9b42a0fce69d8b991746b64f40ce8830725f","platform":"darwin-x64","file":"pal-5bff9b42a0fce69d8b991746b64f40ce8830725f-darwin-x64.zip","sha256":"470be0f0cccbba7815a57d1b326e355a18985f4f130eca7f8ac93cc64ef26efb"},
  {"tool":"pal","version":"5bff9b42a0fce69d8b991746b64f40ce8830725f","platform":"linux-arm64","file":"pal-5bff9b42a0fce69d8b991746b64f40ce8830725f-linux-arm64.zip","sha256":"7af58428de11cf027247a7c8911f356f8072e2899ea48355d4ebe34159739d58","glibc":{"linux-arm64":"2.38"}},
  {"tool":"pal","version":"5bff9b42a0fce69d8b991746b64f40ce8830725f","platform":"linux-x64","file":"pal-5bff9b42a0fce69d8b991746b64f40ce8830725f-linux-x64.zip","sha256":"7ce1a051c118426bf71d09d7fa25c4c64ca50a43b58b6a0c240ca0807e439146","glibc":{"linux-x64":"2.35"}},
  {"tool":"pal","version":"5bff9b42a0fce69d8b991746b64f40ce8830725f","platform":"win32-x64","file":"pal-5bff9b42a0fce69d8b991746b64f40ce8830725f-win32-x64.zip","sha256":"0af2cbca844c8ed576ec9e76c8dfa05f303b865f0d9a02761e70c598cd0b61ce"},
  {"tool":"pal-csharp","version":"b569258c78f65366a5591f75f82b558d6f3f52db","platform":"darwin-arm64","file":"pal-csharp-b569258c78f65366a5591f75f82b558d6f3f52db-darwin-arm64.zip","sha256":"00aaef5e5df95741f82edf08e6c475562fd3e309f39d23856b6e7b9b0ab8789a"},
  {"tool":"pal-csharp","version":"b569258c78f65366a5591f75f82b558d6f3f52db","platform":"darwin-x64","file":"pal-csharp-b569258c78f65366a5591f75f82b558d6f3f52db-darwin-x64.zip","sha256":"386ed86ed9fe08c0adc139ba34d9b7d80e64e2cfc1f65db661dac46862072369"},
  {"tool":"pal-csharp","version":"b569258c78f65366a5591f75f82b558d6f3f52db","platform":"linux-arm64","file":"pal-csharp-b569258c78f65366a5591f75f82b558d6f3f52db-linux-arm64.zip","sha256":"6cea14b223825a52ec5f4007cab2d06f2d3a15b2ddb59862b8a14eba7b345736"},
  {"tool":"pal-csharp","version":"b569258c78f65366a5591f75f82b558d6f3f52db","platform":"linux-x64","file":"pal-csharp-b569258c78f65366a5591f75f82b558d6f3f52db-linux-x64.zip","sha256":"8447fce2523a5c9086efced27274d24b681cf0325ca3aba5026e56fa2d19468a"},
  {"tool":"rust","version":"1.100.0","platform":"darwin-arm64","file":"rust-1.100.0-darwin-arm64.zip","sha256":"0094161d91abce6e1d551a66943fa66a483e482b9079a24a4a7d8bd70b62e5b4"},
  {"tool":"rust","version":"1.100.0","platform":"darwin-x64","file":"rust-1.100.0-darwin-x64.zip","sha256":"57ac944f55b56fbc3cad7b60f4691b9e291db19b0c0c12b1bd358813884a6a0b"},
  {"tool":"rust","version":"1.100.0","platform":"linux-arm64","file":"rust-1.100.0-linux-arm64.zip","sha256":"522462791b97be82e477c9a5d15a20f9f20ca7e1767da29f91bee3cf9cd22dad","glibc":{"linux-arm64":"2.17"}},
  {"tool":"rust","version":"1.100.0","platform":"linux-x64","file":"rust-1.100.0-linux-x64.zip","sha256":"9378dbe6d5faddd8ff5f192cb63d38c1be9ae75381b3876ae89a674dce1747e2","glibc":{"linux-x64":"2.17"}},
  {"tool":"rust","version":"1.100.0","platform":"win32-arm64","file":"rust-1.100.0-win32-arm64.zip","sha256":"03f9f7a2848b7970481c4783239d794aac3debee447ee3442b2a238c17717289"},
  {"tool":"rust","version":"1.100.0","platform":"win32-x64","file":"rust-1.100.0-win32-x64.zip","sha256":"77a98203c1fa0acf8ec1a6b052b86c0d7a616de336f9388514c0a0f854132221"},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"darwin-arm64","file":"temurin-jre-21.0.13.1+2-darwin-arm64.zip","sha256":"aa8e2f128891472f12c01548f00afc35fa1ad377ffb3f16d927ee85e45fc58a5"},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"darwin-x64","file":"temurin-jre-21.0.13.1+2-darwin-x64.zip","sha256":"896547863abece6b8020f9e1734a85f7ea137779441007de931b26578cc272c0"},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"linux-arm64","file":"temurin-jre-21.0.13.1+2-linux-arm64.zip","sha256":"cf21e0072b36eca59357f722caf175c92a221c6c54d9f71f61ef2fedaf0df137","glibc":{"linux-arm64":"2.17"}},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"linux-x64","file":"temurin-jre-21.0.13.1+2-linux-x64.zip","sha256":"62489ab3305d07ba8d3133c7acb51918d0f485e20589c3526c62b028674e3a07","glibc":{"linux-x64":"2.15"}},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"win32-arm64","alias":"win32-x64","file":"temurin-jre-21.0.13.1+2-win32-x64.zip","sha256":"178690c79829376bb0fff86b15aa6863dabb6f867e4abdd6759c9ab5090e769b"},
  {"tool":"temurin-jre","version":"21.0.13.1+2","platform":"win32-x64","file":"temurin-jre-21.0.13.1+2-win32-x64.zip","sha256":"178690c79829376bb0fff86b15aa6863dabb6f867e4abdd6759c9ab5090e769b"},
  {"tool":"tla2tools","version":"1.7.4","platform":null,"file":"tla2tools-1.7.4.zip","sha256":"4bf124015188f52b54e0b34fd46f567d5ac684783805e5db5d05e56a819c96a4"},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"darwin-arm64","file":"verus-0.2026.11.29.f823b28-darwin-arm64.zip","sha256":"2b3304bab18f51685601a08f17a0f3f448a3b333a47236b423c347ec858e0d9b"},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"darwin-x64","file":"verus-0.2026.11.29.f823b28-darwin-x64.zip","sha256":"d41743327283b7d3e62bdf8daa54c4ae6bc1bbfafe8d34c3c5e950d980c10a8b"},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"linux-arm64","file":"verus-0.2026.11.29.f823b28-linux-arm64.zip","sha256":"b9af63731c5ae065644dfb1faf463f28feedb73da1b18f9bc05034a4a7200f42","glibc":{"linux-arm64":"2.39"}},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"linux-x64","file":"verus-0.2026.11.29.f823b28-linux-x64.zip","sha256":"8f131fb75323d03b2f4d764d2cc9b4b5b4aab60cb1e0dfe91b609066938e8612","glibc":{"linux-x64":"2.39"}},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"win32-arm64","file":"verus-0.2026.11.29.f823b28-win32-arm64.zip","sha256":"b0d4e2c85014d68d2c5237e5d0c96fda72e20f974c8908a4397043e602f2976f"},
  {"tool":"verus","version":"0.2026.11.29.f823b28","platform":"win32-x64","file":"verus-0.2026.11.29.f823b28-win32-x64.zip","sha256":"b018503ff1d22e54f0700ca64c4546acfd7d82aae17deebf9149d0b94eecb4ba"},
];
