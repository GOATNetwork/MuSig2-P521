//! Replays libp521 vectors (Draft 4, or Draft 5 with `p521-short-challenge`)
//! byte for byte through the crate's
//! generic API on P-521.

use musig2::secp::{MaybePoint, MaybeScalar, Point, Scalar};
use musig2::{
    adaptor, aggregate_partial_signatures, sign_partial, sign_solo, verify_partial, verify_single,
    AdaptorSignature, AggNonce, BinaryEncoding, CompactSignature, KeyAggContext, LiftedSignature,
    PartialSignature, PubNonce, SecNonce,
};

/// Draft 4 (the default P-521 suite).
#[cfg(not(feature = "p521-short-challenge"))]
mod tables {
    // Expected outputs from libp521 at commit 74aa5e1 (branch codex/packed66),
    // testdata/packed66/*.txt: https://github.com/Roasbeef/libp521/tree/74aa5e1/testdata/packed66
    pub const SCHNORR: &[(&str, &str)] = &[
        ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
        ("signature", "80171d8a76808f07ca12a70df738d1fedacc28658e4b7589802de0a81dec7705365718512ca9a473735a7fb4f7859e7efa4230f880545104632f09996cf82b12746200ca5c2ad3cbd08d25d2b4e09307c697533a57358e3030b6ebc908cf0e02de3a56dc83de9202b24b3175a900ed76a8607acf5361c25f79f21e69e5e4b6ce31fa0112"),
    ];
    pub const SESSION: &[(&str, &str)] = &[
        ("aggregate", "81e9b110dbe8e0dca75d0c469a63fa2f56c06fc7c3fd10fc0356a68e16afc8b69b62e0b8f0f09192779e016cb97476365f6781eb64ec888297c65c2d24b066ea1fcb"),
        ("nonceA", "018618ed787e5698227011852de8ecf70781c2e33a2d60e72c2a4a1bd5ddf05dbf78282766412faed6effa48267098894e72cfeae1120540983e95d8f19d3b20a0aa017d15d74505ed246b31ccb1494e0134eb4fcc71aac99964b295d730a2501d2a655572b9d9760b26f532e0a2359b6d2ebb373daaf24cdf6b72cc872d67242c9b527c"),
        ("nonceB", "815b2e216dddc31b12229f9bd70acc64a038ac1cddfb551567e9660fed9a6a8340175760b858d01fc5b9ed63248db16d2aeccc6405bf2babd87e2a677debecbcdbc080d9373af3695f223802c81f973be8ac259a2909f95b90127e4888d04f98f954fa3dfea918fd00eb678127590ed73c6c8b2b761308b2aa8dba66678fe5e463b06a89"),
        ("shareA", "00b266af4812bb4db3ce6be7de40e3652ac68579a8e14c5a15cfe82db974537e4a30c1a56ca560022cac598d208b3ede424e2ff01b212d5b1a73abc55e8f56a37296"),
        ("shareB", "008fa109366bfeb705216d4befc9a5e17c4d2cfbc06ff96bc532673d4bc9659d2274230ea3c65dfa432c7d6426f5008f07722a2727d2c759f7adbeed83098e3223d0"),
        ("combined", "0196eb42fbff2682ca5cce3f65e9e9bf88bd36c1540ee30e8076c0c70866f08dbee2bd869e5b6db292e6e8fa85627b79b8d53121d7a1b4e137fd81bc3af0c7283bae014207b87e7eba04b8efd933ce0a8946a713b275695145c5db024f6b053db91b6ca4e4b4106bbdfc6fd8d6f147803f6d49c05a1742f3f4b512216ab2e198e4d59666"),
    ];
    pub const PREPROCESS: &[(&str, &str)] = &[
        ("aggregate", "81e9b110dbe8e0dca75d0c469a63fa2f56c06fc7c3fd10fc0356a68e16afc8b69b62e0b8f0f09192779e016cb97476365f6781eb64ec888297c65c2d24b066ea1fcb"),
        ("nonceA", "80082bc292bd70ff26feb5b4d4ad46bec7102d3ea3442c2349998ed7218626cd4d8cc386bf5b5fab5ccf2441334b305b37a245c99c86ff9b57fe9739223624d6d6c581656de97bf304c4367b7e9525c13ab937503bcf3c2d88fc144466f8426359ce8e66a5937d11d11dc3d1a5c804dafbd6347b5c671e3483090432eccb529367f84d25"),
        ("nonceB", "81f30179376031b96f2a65f0733f5466c3c1e1a88eb73c0c9e812b7052de8c8266ee577867e5eb0eb7c7cd7207a6b92e107c1c9f161cdcc952fad51dd3b928215fbe01c83737cbb87c654f6922b51e71d5bd00965fd694a626fac12aea681bfaa99c30564491795cad167dd6e1dec2b9a077ca273e21ca122e3b756669b9715c3e4c2d5d"),
        ("shareA", "00d95787dadc486b8cf2091e488be9ccca05323dd2091217e732a729c3edc7675935f7536bd9e398b25a18c5a0325b38de96a5b8bd73a9ff2b9ff04642e293acdbea"),
        ("shareB", "0020681f0e191fc102814ebb9ef3920383e367d790c5b51e0ad521085ffc40cae9dab2b76b7965f1a7bc218038c74820cba93cd8ceb95d3bcd04cc6ab93da60dc43d"),
        ("combined", "0123fdd32a04437e92fbc6b7c6f3a0d7191a3c663d6bfea7a0a82c162d94b16bda056d34c3cb01b51678fa0a5774d28665df8ee1eb2f8190e345c812d8d59dcd280c00f9bfa6e8f5682c8f7357d9e77f7bd04de89a1562cec735f207c83223ea08324310aa0ad753498a5a163a45d8f9a359aa3fe2918c2d073af8a4bcb0fc2039baa027"),
    ];
    pub const TWEAKED: &[(&str, &str)] = &[
        ("aggregate", "80f9bbd1c44fbeb2ac395b17099286bb89bdee817f63929209041ca129a0cf8aed5a1284514f50b16d6c2efb7be011d5cec227da720ed21091408d3838d80d181541"),
        ("nonceA", "801de795bcb5d716122f908b863cd798635cbe119d5a779b8c8801eb1c5a11cc8d360a2f7efe430fcc877d23b1ea2902e3a2e8bd1bf11fba2f5ce4766284e687c7da81a576605435dc3504dde558ec75ee479336dab30fb28a5375fc9aec0e3c13758776e8cbd7da6b35ac352bfee3edff9e12a926cebc98cc7d1dd74328b41fa2a15975"),
        ("nonceB", "018e0a73d316a95b706182c01f81f2833ec10798f2de3e86f71b7380fe7b9aaa318809b97ee875cbfe3c3259ffa5cc2d2d4d9c8b91e73854b14458a71701271111f181c29329c752d3b33690e4ab79e37a1fc69641887ee02c7f97b3d44523680977668ef7dc7e9377f0c3fd5948478d90ad3f02ab534178c6277558dbeebcb88f88bb07"),
        ("shareA", "00b6c2c4a7ae71073be49e743cdbc53f608ab7a3fc6a0b2522330644276b8052db9816bd20019434daa969595ffb1e13e5a52f1efe63e72489b9b6c2f9b03074cf59"),
        ("shareB", "010b98daa67806fcdb9899e13482d23e4abee3cc03cdfc2a557a400e9fe3337a808727c7fc6fd27ba6226d261b9c74c197149dfa010fc4b54eb0d80ab3dc95ac170f"),
        ("combined", "80e7eab252316da9e678954f34a9733b3f7f0a6b735a2bb6f7acbab3a335df3fb98edb277a1d72ef9c887da41c38f0637c3cde9063510ca8a0ced3dde2a7be1cc7e600ea18fa7de6745c4eafd9c9438396a3183dbba3c6ea05681ebbb58d0f22adb93aa03716468bf8faedadb59eaae9ec3ec120bd34bd2743151ceb581085dfd23f2ad2"),
    ];
    pub const ADAPTOR: &[(&str, &str)] = &[
        ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
        ("even.adaptor", "80652bf3c52927a432c73dbc3391c04eb0bf7a596efdb53f0d24cf03dab8f177ace4383c0c6d5e3014237112feaf137e79a329d7e1e6d8931738d5ab5096ec8f3078"),
        ("even.presignature", "017783a3a453ba2c949508c1c47d9452d0471c4124e334ce6a8fc077f7519f320f80969ebdf45b0be188418c5b05092a3925dddec79414853f893f7ad09478684fe80101d9d8d2a0db0dd7749f7601832128196eebfc3309c6416bbf91106f3e217e1b6f4df149367cb5cd8c7b26afd1cdf17df3a1d91d398522b00230a02a28a583658d"),
        ("even.signature", "017783a3a453ba2c949508c1c47d9452d0471c4124e334ce6a8fc077f7519f320f80969ebdf45b0be188418c5b05092a3925dddec79414853f893f7ad09478684fe80101d9d8d2a0db0dd7749f7601832128196eebfc3309c6416bbf91106f3e217e1b6f4df149367cb5cd8c7b26afd1cdf17df3a1d91d398522b00230a02a28a5836592"),
        ("even.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005"),
        ("odd.adaptor", "8056d5d1d99d5b7f6346eeb65fda0b073a0c5f22e0e8f5483228f018d2c2f7114c5d8c308d0abfc698d8c9a6df30dce3bbc46f953f50fdc2619a01cead882816ecd4"),
        ("odd.presignature", "809bf4ef7700ca194ce11c0a85e4d0a5c52397d20346205cba3bb9b0b9dfbf3b5a24ceb009457f43ca82eb41f41aea048bfb740d7063da90f3cf027efbe53273d8c6010571fbef3c7fe42f880c3e6d6dcadcb0455b3487c3f0a9cc7df1b8a42129313c4cd2be38ef834fff4b62296a3ff119589e32be40f0ee2aec9d49ac9eade44f0731"),
        ("odd.signature", "809bf4ef7700ca194ce11c0a85e4d0a5c52397d20346205cba3bb9b0b9dfbf3b5a24ceb009457f43ca82eb41f41aea048bfb740d7063da90f3cf027efbe53273d8c6010571fbef3c7fe42f880c3e6d6dcadcb0455b3487c3f0a9cc7df1b8a42129313c4cd2be38ef834fff4b62296a3ff119589e32be40f0ee2aec9d49ac9eade44f0738"),
        ("odd.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007"),
    ];
}

/// Draft 5, `libp521/v5`, the 256-bit challenge (`p521-short-challenge`).
#[cfg(feature = "p521-short-challenge")]
mod tables {
    // Expected outputs from libp521 at commit 7e50470, testdata/short256/*.txt:
    // https://github.com/Roasbeef/libp521/tree/7e5047059d3e74c72c6b2e7e0d2bc7379571faba/testdata/short256
    // SCHNORR is the public/signature pair of shake256.txt.
    pub const SCHNORR: &[(&str, &str)] = &[
        ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
        ("signature", "01903059e82657b1a50a74683ba6c1c66914068c587d7e8b754cfe77daadabf7b08a71bb926ce706ffaad9055cbbdd8382f3a03080ed86c4e5beebfda09f2f921fff00583ada77f70cb2f61e0bb032a762faa61795c79fefdfeffeb80627bb5ab458b2ad96c036a24aac7c9eec39b81f5fcc4e1c0adf971f1f28f03aaadcf4e9107cbbf0"),
    ];
    pub const SESSION: &[(&str, &str)] = &[
        ("aggregate", "814042a8591e1187f86540d9379dac642d9cce4c0db9d1e07ca8e234d19d9f17766ee5cd5d4ce7ba57452e2848ff9500edd0220ec6aa4b47b2099569ccc963abc02c"),
        ("nonceA", "81863218228bf31f63165cf076d3cba79ca9da5d86ede486c7eac14a00df6338a53f161dfe57703f0352a496687f430dc5105ddb05e6633c43f2e29e7b77b8ccb4b680ae6e7b149ef61d67b26c750631ffcbfe5175dfa05a6ecd20b1f9f8ef58e2364761b0736f6e5666ead994ee7f84953364cd3325ccd6996c350d07fd1adb8ad8e0d4"),
        ("nonceB", "81900417ff01e19a4136ed4b1e8ad08c8f175657b45c1dc9118a3a49a9b604ce0709d1134c30bea700fe20d1e8f4620ab97b647ba33596eac6b0d5c490cf0fdfea9c80c7b4412812aefa98a65a374d5babac30c94b206612d1de7684226a5dd68654d42b3621f62e6eca9a821dd31462d18705a8f120dde2b00a34efb1b09154173199dc"),
        ("shareA", "00c04e51c236a33d2801f507d96de68171caf7d7f7c9fda2749e9953fc32e988ce6c4f612edb75c7dec75658850d741cd4eb8549824c1648faa98158352641055979"),
        ("shareB", "00ec0240222cb7775f36ecd40d2a37d0b84d8fca91f47180262255eb9046c2e0f5f3532024b6076230bfb3eec59983f0b3ba3fe720e0c3ce206d9bc3ffc1ef9b2532"),
        ("combined", "005407ebac0bb7b00e21daa7a474104d71b09abd42d12be3df9205f16bf2e1009f1897751ac687c32f1ae2314b4e543b75c309f69518820e1080f2e024a81c25122801ac5091e4635ab48738e1dbe6981e522a1887a289be6f229ac0ef3f8c79ac69c45fa28153917d2a0f870a474aa6f80d88a5c530a32cda171b171d1c34e830a07eab"),
    ];
    pub const PREPROCESS: &[(&str, &str)] = &[
        ("aggregate", "814042a8591e1187f86540d9379dac642d9cce4c0db9d1e07ca8e234d19d9f17766ee5cd5d4ce7ba57452e2848ff9500edd0220ec6aa4b47b2099569ccc963abc02c"),
        ("nonceA", "8067f53246fb7073ce39f3689828da8b7d6b95524078373afb1269dcdcdbdc3492f28bf426936d5049da364cede08123db73865017d8bf8c8ef518ace189576f5cc981757f0df2a8c2dd7c005bfe34364e87f7561cde6af8e9fce8ab0941c2039f6c7508c08afd1a97150ac627ea5fdcb4b1a48ff1b340d39ba134b8d1c9d0d7ca5a8235"),
        ("nonceB", "803bbd6d48a741fc5c5938b126e92c02b5de22a3c256e0b7df01dfd87a16a2c871d8bba39ede5872d2fb152387df4f9bc7112ca1b09b6d1f96ff31fc15c3715a75ee007f0b234839193c545c09709f3b6eabde9a81759a2cb0825632998c2d1e52dd40517901b411c97ffb17df9641177b429a589468dbe68453d0b5df0ce18edc90ff87"),
        ("shareA", "01773fbbb49c4f65877069ebcb8e551658e5ba808ea409c4e9753b1194db7462d3e4cb48ae0ce7a47080a493e318e54329ddd7650d5fa2d700cfa0da8a2a53c8a572"),
        ("shareB", "008480ac9983f0e4c462e3e59e9a59abc9d2d2359f686ba689d61e4277df14ca807f99c30b967ccfab3a057c689611a6679cba6a3ba3b1aaa5ff6cf3f35fc98f1edb"),
        ("combined", "00f0c35e29b358249276e2b726883506455364ed2221c0905a0b3fd0e167019d55a02b9dfec1f54273a0e300611ef685fd89266903aa33dad2e908f61ba684ef9ece01fbc0684e20404a4bd34dd16a28aec222b88cb62e0c756b734b59540cba892d5464650bb9a364741bbaaa104baef6e9917a91cf49035481a6cf0dce7d8a1d57c44d"),
    ];
    pub const TWEAKED: &[(&str, &str)] = &[
        ("aggregate", "00eacc9ab1d5d898301b9667687335dbe08e5e3b56b354bc68d5e6d6f3547d908296783cc4b5c4545a9dccf59c875c8286e41f65fa016d76c293eb90461bd1d6e6a8"),
        ("nonceA", "81499406768e1f14c17e098def0b01ae00b174d72912ca420caf4aecefee3e18acae92298394a08a387e58a7e25db50c9f0b7891f0b9e08c18f4f838c27b3b1560f0010611490113458d8a282fcba19dd10ca269b3fc0a644842234f6e27c6235b4eded2ec3f93365dfc982decdfd34c47bfb2751b2a5ffbcd46bef62b64e12a5d83dea9"),
        ("nonceB", "0037c9fe402c1fa8bb2a5ccb341b30d5da00b728329f2c62d8e9c68b9bcacc974961a5265d9e569d1d35293f924ef49df6156ad314384940ab19e62c70671a6b9a59800705247457dadd23712309f13b77c3878b52453705dba73cedd587567d1e85b1b46a166f429db4f8ecc8ece7244db2ebd9145201db43fb257dc3e20ca811aad8d0"),
        ("shareA", "0085dcae6fc84e830ad7f5176e01314e10ec99a8c5c7fed961e5238c310afefb28985aeae7d73cc53ba541285794d36b8d4e6dbd99e758daf6b3fe81fcadc2d370c1"),
        ("shareB", "0076dc254a2cb1bffa26b2d437570a738e49958be9664162100ff2c2e8581674c8c01d5574792f916b35429d44e785da101f74daa5c80a301b992912bb913dba6334"),
        ("combined", "8025987fff10e24f6d1cf3477afd74117ce29fbb60132fe84dc5e175a1a020a60831493def2a9252dec623f562fb3e09edbd83097ff79a043a2b3d6ceae20ee30f0100fcb8d3b9f5004304fea7eba5583bc19f362f34af2e403b71f5164f1963156ff15afd6c7ef5a71a0845fd2717f9415adf0fef76ba01e7d7ba2b3647b7c69e5c7103"),
    ];
    pub const ADAPTOR: &[(&str, &str)] = &[
        ("public", "81a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37ad7d"),
        ("even.adaptor", "01585389e359e1e21826a2f5bf157156d488ed34541b988746992c4ab145b8c6b6657429e1396134da35f3c556df725a318f4f50babd85cd28661f45627967cbe207"),
        ("even.presignature", "00e9d5814da3f7cf70263d5eb6705451d0104de7126871f0008ae578f18c9b2a48b704b97b3a587aa56f6af9d9c29bd805db7e131928a971aeb4e9d3d51c566301e2007731c9b91267b07468c8377caeadceee8fa16653570f9cd8dec0dfc8feac5502cc4ec03e2fde42949806a7595967813d88bcdd936308938b32d67a6006cea8f19f"),
        ("even.signature", "00e9d5814da3f7cf70263d5eb6705451d0104de7126871f0008ae578f18c9b2a48b704b97b3a587aa56f6af9d9c29bd805db7e131928a971aeb4e9d3d51c566301e2007731c9b91267b07468c8377caeadceee8fa16653570f9cd8dec0dfc8feac5502cc4ec03e2fde42949806a7595967813d88bcdd936308938b32d67a6006cea8f1a8"),
        ("even.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009"),
        ("odd.adaptor", "8056d5d1d99d5b7f6346eeb65fda0b073a0c5f22e0e8f5483228f018d2c2f7114c5d8c308d0abfc698d8c9a6df30dce3bbc46f953f50fdc2619a01cead882816ecd4"),
        ("odd.presignature", "812ef34fb11a416aec59ecfdc190ee5cdd4578e1968630944ee24bb21e16e0372b37cf0dc5f9f406bab172842c01d478ba903b510b10390ab0ce98091a22d46b43f600576d516514e13c08c7adb2e927e1f1649fb404489d5e15aa714b54c63ca6e7e5564ffce045cb171ee4c10f90386403285705e35a38a2a0b4cd91ce0a7aa67c70b2"),
        ("odd.signature", "812ef34fb11a416aec59ecfdc190ee5cdd4578e1968630944ee24bb21e16e0372b37cf0dc5f9f406bab172842c01d478ba903b510b10390ab0ce98091a22d46b43f600576d516514e13c08c7adb2e927e1f1649fb404489d5e15aa714b54c63ca6e7e5564ffce045cb171ee4c10f90386403285705e35a38a2a0b4cd91ce0a7aa67c70b9"),
        ("odd.secret", "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007"),
    ];
}

use tables::*;

fn get(table: &[(&str, &str)], key: &str) -> Vec<u8> {
    let hex = table.iter().find(|(k, _)| *k == key).expect(key).1;
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn scalar(v: u8) -> Scalar {
    let mut b = [0u8; 66];
    b[65] = v;
    Scalar::from_slice(&b).unwrap()
}

fn int32(v: u8) -> [u8; 32] {
    let mut b = [0u8; 32];
    b[31] = v;
    b
}

#[test]
fn schnorr_vector() {
    let d = scalar(3);
    let pk = d.base_point_mul();
    assert_eq!(pk.serialize().to_vec(), get(SCHNORR, "public"));
    let sig: CompactSignature = sign_solo(d, b"libp521", int32(4));
    assert_eq!(sig.to_bytes().to_vec(), get(SCHNORR, "signature"));
    verify_single(pk, sig, b"libp521").unwrap();
    assert!(verify_single(pk, sig, b"").is_err());
}

#[test]
fn adaptor_vectors() {
    let d = scalar(3);
    let pk = d.base_point_mul();
    for label in ["even", "odd"] {
        // The secret is fixed per draft: 5 and 7 in Draft 4, 9 and 7 in Draft 5.
        let t = scalar(*get(ADAPTOR, &format!("{label}.secret")).last().unwrap());
        let adaptor_point = t.base_point_mul();
        assert_eq!(
            adaptor_point.serialize().to_vec(),
            get(ADAPTOR, &format!("{label}.adaptor"))
        );

        let pre: AdaptorSignature = adaptor::sign_solo(d, b"libp521", int32(4), adaptor_point);
        adaptor::verify_single(pk, &pre, b"libp521", adaptor_point).unwrap();

        // libp521 carries the adapted nonce, C(kG + T) || s'.
        let (r, s): (MaybePoint, MaybeScalar) = pre.unzip();
        let mut carried = (r + adaptor_point).serialize().to_vec();
        carried.extend_from_slice(&s.serialize());
        assert_eq!(carried, get(ADAPTOR, &format!("{label}.presignature")));

        let sig: LiftedSignature = pre.adapt(t).unwrap();
        assert_eq!(
            sig.to_bytes().to_vec(),
            get(ADAPTOR, &format!("{label}.signature"))
        );
        verify_single(pk, sig, b"libp521").unwrap();

        let revealed: MaybeScalar = pre.reveal_secret(&sig).unwrap();
        assert_eq!(
            revealed.serialize().to_vec(),
            get(ADAPTOR, &format!("{label}.secret"))
        );
    }
}

enum Mode {
    Bound,
    Preprocessed,
    Tweaked,
}

fn session(table: &[(&str, &str)], first: u8, second: u8, mode: Mode) {
    let (a, b) = (scalar(3), scalar(5));
    let msg = int32(1);
    let mut ctx = KeyAggContext::new([a.base_point_mul(), b.base_point_mul()]).unwrap();
    if let Mode::Tweaked = mode {
        ctx = ctx
            .with_plain_tweak(scalar(7))
            .unwrap()
            .with_plain_tweak(scalar(11))
            .unwrap();
    }
    let q: Point = ctx.aggregated_pubkey();
    assert_eq!(q.serialize().to_vec(), get(table, "aggregate"));

    let known = |sk: Scalar, seed: u8, with_message: bool| {
        let builder = SecNonce::build_with_seckey(int32(seed), sk).with_key_agg_ctx(&ctx);
        if with_message {
            builder.with_message(&msg).build()
        } else {
            builder.build()
        }
    };
    let (na, nb) = match mode {
        Mode::Bound => (known(a, first, true), known(b, second, true)),
        Mode::Preprocessed => (known(a, first, false), known(b, second, false)),
        Mode::Tweaked => (
            SecNonce::build_with_seckey(int32(first), a).build(),
            known(b, second, true),
        ),
    };
    let nonces: [PubNonce; 2] = [na.public_nonce(), nb.public_nonce()];
    assert_eq!(nonces[0].to_bytes().to_vec(), get(table, "nonceA"));
    assert_eq!(nonces[1].to_bytes().to_vec(), get(table, "nonceB"));

    let aggnonce = AggNonce::sum(&nonces);
    let za: PartialSignature = sign_partial(&ctx, a, na, &aggnonce, msg).unwrap();
    let zb: PartialSignature = sign_partial(&ctx, b, nb, &aggnonce, msg).unwrap();
    assert_eq!(za.serialize().to_vec(), get(table, "shareA"));
    assert_eq!(zb.serialize().to_vec(), get(table, "shareB"));
    verify_partial(&ctx, za, &aggnonce, a.base_point_mul(), &nonces[0], msg).unwrap();
    verify_partial(&ctx, zb, &aggnonce, b.base_point_mul(), &nonces[1], msg).unwrap();
    assert!(verify_partial(&ctx, za, &aggnonce, b.base_point_mul(), &nonces[1], msg).is_err());

    let sig: CompactSignature =
        aggregate_partial_signatures(&ctx, &aggnonce, [za, zb], msg).unwrap();
    assert_eq!(sig.to_bytes().to_vec(), get(table, "combined"));
    verify_single(q, sig, msg).unwrap();
}

#[test]
fn session_vector() {
    session(SESSION, 8, 9, Mode::Bound);
}

#[test]
fn preprocess_vector() {
    session(PREPROCESS, 10, 11, Mode::Preprocessed);
}

#[test]
fn tweaked_vector() {
    session(TWEAKED, 12, 13, Mode::Tweaked);
}

#[test]
fn packed_points() {
    let p = scalar(3).base_point_mul();
    let bytes = p.serialize();
    assert_eq!(bytes.len(), 66);
    assert_eq!(Point::from_slice(&bytes).unwrap(), p);
    // The parity bit selects -P.
    let mut flipped = bytes;
    flipped[0] ^= 0x80;
    assert_eq!(Point::from_slice(&flipped).unwrap(), -p);
    // Any of bits 6..1 set puts X at or above 2^521.
    for bit in 1..7 {
        let mut bad = bytes;
        bad[0] |= 1 << bit;
        assert!(Point::from_slice(&bad).is_err(), "bit {bit}");
    }
    // X = p is rejected.
    let mut x_is_p = [0xffu8; 66];
    x_is_p[0] = 0x01;
    assert!(Point::from_slice(&x_is_p).is_err());
    // SEC1 compressed input is still accepted.
    assert_eq!(Point::from_slice(&p.serialize_sec1()).unwrap(), p);
}

#[test]
fn key_aggregation_rules() {
    let (a, b) = (scalar(3).base_point_mul(), scalar(5).base_point_mul());
    assert!(KeyAggContext::new([a]).is_err());
    assert!(KeyAggContext::new([a, b, a]).is_err());
    let ab: Point = KeyAggContext::new([a, b]).unwrap().aggregated_pubkey();
    let ba: Point = KeyAggContext::new([b, a]).unwrap().aggregated_pubkey();
    assert_ne!(ab, ba);
    assert!(KeyAggContext::new([a, b])
        .unwrap()
        .with_xonly_tweak(scalar(7))
        .is_err());
    assert!(KeyAggContext::new([a, b])
        .unwrap()
        .with_tweak(scalar(7), true)
        .is_err());
}

#[test]
fn signatures_keep_odd_r() {
    // libp521 does not negate to even Y: about half of all signatures carry
    // an R with odd Y, flagged in bit 7 of the first byte.
    let d = scalar(3);
    let odd = (0u8..32).any(|i| {
        let sig: CompactSignature = sign_solo(d, [i], int32(4));
        sig.to_bytes()[0] & 0x80 != 0
    });
    assert!(odd);
}

/// libp521's NonceGen has no extra-input slot. Extra inputs, and an
/// aggregated key given without its roster, must still change the nonce, so
/// that a reused seed salted per session cannot repeat a nonce.
#[test]
fn nonce_salts_separate_sessions() {
    let sk = Scalar::two();
    let seed = [7u8; musig2::widths::NONCE_SEED];
    let nonce = |extra: Option<&[u8; 9]>, q: Option<Point>| {
        let mut b = musig2::SecNonce::build_with_seckey(seed, sk);
        if let Some(e) = extra {
            b = b.with_extra_input(e);
        }
        if let Some(q) = q {
            b = b.with_aggregated_pubkey(q);
        }
        b.build().public_nonce()
    };
    let plain = nonce(None, None);
    let s1 = nonce(Some(b"session-1"), None);
    let s2 = nonce(Some(b"session-2"), None);
    let q = nonce(None, Some(Point::generator()));
    assert_ne!(s1, s2);
    assert_ne!(plain, s1);
    assert_ne!(plain, q);
}

/// libp521 hashes the message only in the known-roster mode. Without the
/// roster the message is salted into the fresh randomness, so one seed and
/// key never give two messages the same nonce.
#[test]
fn message_changes_the_nonce_in_every_mode() {
    let sk = Scalar::two();
    let seed = [7u8; musig2::widths::NONCE_SEED];
    let q = Point::generator();
    let pubkeys = [Scalar::two(), Scalar::max()].map(|k| k.base_point_mul());
    let ctx = musig2::KeyAggContext::new(pubkeys).unwrap();

    let early = |m: Option<&'static [u8; 3]>| {
        let mut b = musig2::SecNonce::build_with_seckey(seed, sk);
        if let Some(m) = m {
            b = b.with_message(m);
        }
        b.build().public_nonce()
    };
    assert_ne!(early(Some(b"one")), early(Some(b"two")));
    assert_ne!(early(Some(b"one")), early(None));

    let generate =
        |m: &[u8], extra: &[u8]| musig2::SecNonce::generate(seed, sk, q, m, extra).public_nonce();
    assert_ne!(generate(b"one", b"x"), generate(b"two", b"x"));
    assert_eq!(generate(b"one", b"x"), generate(b"one", b"x"));
    // The message, the aggregated key and an extra input stay distinct fields.
    assert_ne!(generate(b"one", b"x"), generate(b"x", b"one"));
    assert_ne!(generate(b"", b"one"), generate(b"one", b""));
    let lone_message = musig2::SecNonce::build_with_seckey(seed, sk)
        .with_message(&q.serialize())
        .build()
        .public_nonce();
    let lone_key = musig2::SecNonce::build_with_seckey(seed, sk)
        .with_aggregated_pubkey(q)
        .build()
        .public_nonce();
    assert_ne!(lone_message, lone_key);

    let roster = |m: &'static [u8]| {
        musig2::SecNonce::build_with_seckey(seed, sk)
            .with_key_agg_ctx(&ctx)
            .with_message(&m)
            .build()
            .public_nonce()
    };
    assert_ne!(roster(b"one"), roster(b"two"));
}

#[test]
fn first_round_without_seckey_is_rejected() {
    let pubkeys = [Scalar::two(), Scalar::max()].map(|k| k.base_point_mul());
    let ctx = musig2::KeyAggContext::new(pubkeys).unwrap();
    let result = musig2::FirstRound::new(
        ctx,
        [0u8; musig2::widths::NONCE_SEED],
        0,
        musig2::SecNonceSpices::new(),
    );
    assert!(matches!(
        result,
        Err(musig2::errors::RoundSetupError::MissingSecretKey)
    ));
}

/// The experimental 131-byte encoding (Delving, sipa post 4, roasbeef post
/// 15) carries the same signature: draft 4's bytes with the two header bytes
/// merged as `y00000sx`.
#[test]
fn packed131_round_trips_and_verifies() {
    use musig2::{LiftedSignature, PACKED_SIGNATURE_SIZE};

    let d = scalar(3);
    let pk = d.base_point_mul();
    let sig: CompactSignature = sign_solo(d, b"libp521", int32(4));
    let draft4 = get(SCHNORR, "signature");
    let packed = sig.to_packed131().unwrap();
    assert_eq!(packed.len(), PACKED_SIGNATURE_SIZE);
    assert_eq!(packed[0], draft4[0] | (draft4[66] << 1));
    assert_eq!(&packed[1..66], &draft4[1..66]);
    assert_eq!(&packed[66..], &draft4[67..]);

    let back = CompactSignature::from_packed131(&packed).unwrap();
    assert_eq!(back, sig);
    verify_single(pk, back, b"libp521").unwrap();

    // Real signatures, whatever headers they happen to produce; every
    // header byte is covered deterministically in packed131_header_space.
    let mut seen = std::collections::HashSet::new();
    for i in 0u32..400 {
        let sig: LiftedSignature = sign_solo(d, i.to_be_bytes(), int32(4));
        let packed = sig.to_packed131();
        seen.insert(packed[0]);
        assert_eq!(LiftedSignature::from_packed131(&packed).unwrap(), sig);
        verify_single(
            pk,
            LiftedSignature::from_packed131(&packed).unwrap(),
            i.to_be_bytes(),
        )
        .unwrap();
    }
    assert!(seen.iter().all(|h| h & 0x7C == 0));
}

#[test]
fn packed131_rejects_non_canonical_input() {
    use musig2::LiftedSignature;

    let sig: CompactSignature = sign_solo(scalar(3), b"libp521", int32(4));
    let packed = sig.to_packed131().unwrap();

    for bit in 2..7 {
        let mut bad = packed;
        bad[0] |= 1 << bit;
        assert!(
            CompactSignature::from_packed131(&bad).is_err(),
            "reserved bit {bit}"
        );
        assert!(
            LiftedSignature::from_packed131(&bad).is_err(),
            "reserved bit {bit}"
        );
    }
    assert!(CompactSignature::from_packed131(&packed[..130]).is_err());
    assert!(CompactSignature::from_packed131(&[packed.as_slice(), &[0]].concat()).is_err());
    assert!(CompactSignature::from_packed131(&sig.to_bytes()).is_err());

    // s with all 521 bits set is above the group order.
    let mut big_s = packed;
    big_s[0] |= 0b10;
    big_s[66..].fill(0xFF);
    assert!(CompactSignature::from_packed131(&big_s).is_err());
}

/// Expected 131-byte encodings computed independently of this crate, from
/// the draft 4 vectors by integer arithmetic on the layout (x and s split at
/// bit 520, y from bit 527 of the packed R). The MuSig2 one is the combined
/// signature of libp521's two-signer session.
const PACKED131: &[(&str, &str)] = &[
    // The inputs: Draft 4 signatures, whichever draft this build signs with.
    // The codec only re-encodes bytes.
    ("schnorr.draft4", "80171d8a76808f07ca12a70df738d1fedacc28658e4b7589802de0a81dec7705365718512ca9a473735a7fb4f7859e7efa4230f880545104632f09996cf82b12746200ca5c2ad3cbd08d25d2b4e09307c697533a57358e3030b6ebc908cf0e02de3a56dc83de9202b24b3175a900ed76a8607acf5361c25f79f21e69e5e4b6ce31fa0112"),
    ("musig2.draft4", "0196eb42fbff2682ca5cce3f65e9e9bf88bd36c1540ee30e8076c0c70866f08dbee2bd869e5b6db292e6e8fa85627b79b8d53121d7a1b4e137fd81bc3af0c7283bae014207b87e7eba04b8efd933ce0a8946a713b275695145c5db024f6b053db91b6ca4e4b4106bbdfc6fd8d6f147803f6d49c05a1742f3f4b512216ab2e198e4d59666"),
    ("schnorr", "80171d8a76808f07ca12a70df738d1fedacc28658e4b7589802de0a81dec7705365718512ca9a473735a7fb4f7859e7efa4230f880545104632f09996cf82b127462ca5c2ad3cbd08d25d2b4e09307c697533a57358e3030b6ebc908cf0e02de3a56dc83de9202b24b3175a900ed76a8607acf5361c25f79f21e69e5e4b6ce31fa0112"),
    ("musig2", "0396eb42fbff2682ca5cce3f65e9e9bf88bd36c1540ee30e8076c0c70866f08dbee2bd869e5b6db292e6e8fa85627b79b8d53121d7a1b4e137fd81bc3af0c7283bae4207b87e7eba04b8efd933ce0a8946a713b275695145c5db024f6b053db91b6ca4e4b4106bbdfc6fd8d6f147803f6d49c05a1742f3f4b512216ab2e198e4d59666"),
];

#[test]
fn packed131_matches_independent_vectors() {
    use musig2::LiftedSignature;
    for (label, draft4) in [
        ("schnorr", get(PACKED131, "schnorr.draft4")),
        ("musig2", get(PACKED131, "musig2.draft4")),
    ] {
        let sig = LiftedSignature::from_bytes(&draft4).unwrap();
        let expected = get(PACKED131, label);
        assert_eq!(sig.to_packed131().to_vec(), expected, "{label}");
        assert_eq!(
            LiftedSignature::from_packed131(&expected).unwrap(),
            sig,
            "{label}"
        );
    }
}

/// All 256 header bytes: exactly the eight with bits 2 to 6 clear decode,
/// each back to the draft 4 header bytes it came from.
#[test]
fn packed131_header_space() {
    let sig: CompactSignature = sign_solo(scalar(3), b"libp521", int32(4));
    let base = sig.to_packed131().unwrap();
    let mut valid = Vec::new();
    for header in 0u8..=255 {
        let mut bytes = base;
        bytes[0] = header;
        match CompactSignature::from_packed131(&bytes) {
            Ok(decoded) => {
                valid.push(header);
                let draft4 = musig2::BinaryEncoding::to_bytes(&decoded);
                assert_eq!(draft4[0], header & 0x81);
                assert_eq!(draft4[66], (header >> 1) & 1);
                assert_eq!(decoded.to_packed131().unwrap(), bytes);
            }
            Err(_) => assert_ne!(header & 0x7C, 0, "header {header:#04x} rejected"),
        }
    }
    assert_eq!(valid, [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]);
}

/// A draft 4 signature whose R header has any of bits 6 through 1 set is not
/// a canonical packed point, and a `CompactSignature` built by hand with such
/// an `rx` refuses to pack.
#[test]
fn non_canonical_r_header_is_rejected() {
    let sig: CompactSignature = sign_solo(scalar(3), b"libp521", int32(4));
    for bit in 1..7 {
        let mut bytes = sig.to_bytes();
        bytes[0] |= 1 << bit;
        assert!(CompactSignature::from_bytes(&bytes).is_err(), "bit {bit}");
        let mut forged = sig;
        forged.rx[0] |= 1 << bit;
        assert!(forged.to_packed131().is_none(), "bit {bit}");
    }
}

/// libp521: infinity has no encoding, and 66 zero bytes are the finite point
/// with x = 0.
#[test]
fn packed_zeros_are_a_finite_point() {
    let zeros = [0u8; 66];
    let p = Point::try_from(&zeros[..]).unwrap();
    assert_eq!(
        MaybePoint::try_from(&zeros[..]).unwrap(),
        MaybePoint::Valid(p)
    );
    assert_eq!(
        format!("{:x}", p).parse::<MaybePoint>().unwrap(),
        MaybePoint::Valid(p)
    );
}

/// libp521 rejects infinity for U, V and R = U + bV instead of substituting
/// the generator.
#[test]
fn infinite_aggregate_nonce_is_rejected() {
    use musig2::errors::SigningError;
    let seckeys = [scalar(3), scalar(5)];
    let ctx = musig2::KeyAggContext::new(seckeys.map(|k| k.base_point_mul())).unwrap();
    let secnonce = musig2::SecNonce::build_with_seckey(int32(1), seckeys[0])
        .with_key_agg_ctx(&ctx)
        .with_message(b"m")
        .build();
    let ours = secnonce.public_nonce();
    // A cosigner who sends the negation of our pair cancels both columns.
    let theirs = musig2::PubNonce::new(-ours.R1, -ours.R2);
    let aggnonce = musig2::AggNonce::sum([ours, theirs]);
    let err = musig2::sign_partial::<musig2::PartialSignature>(
        &ctx, seckeys[0], secnonce, &aggnonce, b"m",
    )
    .unwrap_err();
    assert_eq!(err, SigningError::InvalidAggregatedNonce);
}

/// libp521 rejects a nonce pair that another signer already sent, while the
/// same pair again in the same slot stays a no-op.
#[test]
fn duplicate_nonce_pairs_are_rejected() {
    use musig2::errors::ContributionFaultReason;
    let seckeys = [scalar(3), scalar(5), scalar(7)];
    let ctx = musig2::KeyAggContext::new(seckeys.map(|k| k.base_point_mul())).unwrap();
    let spices = musig2::SecNonceSpices::new()
        .with_seckey(seckeys[0])
        .with_message(b"m");
    let mut round = musig2::FirstRound::new(ctx.clone(), int32(1), 0, spices).unwrap();
    let ours = round.our_public_nonce();

    // Echoing our own pair back is rejected.
    let err = round.receive_nonce(1, ours.clone()).unwrap_err();
    assert_eq!(err.reason, ContributionFaultReason::DuplicateNonce);

    let other = musig2::SecNonce::build_with_seckey(int32(2), seckeys[1])
        .with_key_agg_ctx(&ctx)
        .build()
        .public_nonce();
    round.receive_nonce(1, other.clone()).unwrap();
    round.receive_nonce(1, other.clone()).unwrap(); // idempotent
    let err = round.receive_nonce(2, other).unwrap_err();
    assert_eq!(err.reason, ContributionFaultReason::DuplicateNonce);
}

/// libp521 requires the message given at nonce generation at signing.
#[test]
fn first_round_enforces_the_bound_message() {
    use musig2::errors::{RoundFinalizeError, SigningError};
    let seckeys = [scalar(3), scalar(5)];
    let ctx = musig2::KeyAggContext::new(seckeys.map(|k| k.base_point_mul())).unwrap();
    let mut rounds: Vec<musig2::FirstRound> = (0..2)
        .map(|i| {
            let spices = musig2::SecNonceSpices::new()
                .with_seckey(seckeys[i])
                .with_message(b"bound");
            musig2::FirstRound::new(ctx.clone(), int32(i as u8 + 1), i, spices).unwrap()
        })
        .collect();
    let nonces: Vec<_> = rounds.iter().map(|r| r.our_public_nonce()).collect();
    for r in rounds.iter_mut() {
        for (i, n) in nonces.iter().enumerate() {
            r.receive_nonce(i, n.clone()).unwrap();
        }
    }
    let second = rounds.pop().unwrap();
    let first = rounds.pop().unwrap();
    assert!(matches!(
        first.finalize(seckeys[0], b"other".as_slice()),
        Err(RoundFinalizeError::SigningError(
            SigningError::MessageMismatch
        ))
    ));
    assert!(second.finalize(seckeys[1], b"bound".as_slice()).is_ok());
}

/// The two drafts are separate profiles: a signature made under one does
/// not verify under the other.
#[test]
fn drafts_do_not_cross_verify() {
    let pk = scalar(3).base_point_mul();
    let draft4 = CompactSignature::from_bytes(&get(PACKED131, "schnorr.draft4")).unwrap();
    let ours: CompactSignature = sign_solo(scalar(3), b"libp521", int32(4));
    verify_single(pk, ours, b"libp521").unwrap();
    #[cfg(not(feature = "p521-short-challenge"))]
    assert_eq!(ours, draft4);
    #[cfg(feature = "p521-short-challenge")]
    {
        assert_ne!(ours, draft4);
        assert!(verify_single(pk, draft4, b"libp521").is_err());
    }
}

/// Draft 5's challenge is a 256-bit integer: the top 34 of its 66 bytes are
/// zero, for any inputs.
#[cfg(feature = "p521-short-challenge")]
#[test]
fn draft5_challenge_is_256_bits() {
    use musig2::compute_challenge_hash_tweak;
    assert_eq!(musig2::ciphersuite::ID, "libp521/v5");
    assert_eq!(musig2::ciphersuite::CHALLENGE_BYTES, 32);
    let q = scalar(3).base_point_mul();
    for i in 0..64u8 {
        let r = scalar(i + 1).base_point_mul().serialize();
        let e: MaybeScalar = compute_challenge_hash_tweak(&r, &q, [i; 32]);
        let bytes = e.serialize();
        assert!(
            bytes[..34].iter().all(|&b| b == 0),
            "challenge {i} wider than 256 bits"
        );
        assert_ne!(e, MaybeScalar::Zero);
    }
}
