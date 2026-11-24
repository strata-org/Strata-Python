/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Util.Sha256
meta import StrataDyn.Util.Sha256
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # SHA-256

FIPS 180-4's test vectors (the empty message, "abc" and the 448-bit message), and messages whose
lengths are at the padding's boundaries: 55 bytes is the longest that leaves room for the length
in its last block, and 56 the shortest that needs a second padding block. The digests are those
that Python's `hashlib` gives; `StrataPythonTestExtra/Sha256Test.lean` compares the two on more
messages. The time is linear in the message's length. -/

namespace Strata.Dyn.Util.Sha256Test

open Strata.Dyn.Util Strata.Dyn.ScaleTiming

/-- `n` bytes of "a". -/
def as (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 97)

-- FIPS 180-4's vectors.
#guard Sha256.hex .empty == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- The lengths at the padding's boundaries.
#guard [0, 1, 55, 56, 63, 64, 65, 119, 120].map (Sha256.hex ∘ as) == [
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  "ca978112ca1bbdcafac231b39a23dc4da786eff8147c4e72b9807785afee48bb",
  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
  "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
  "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0",
  "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb",
  "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"]

-- The padding of a message that leaves 55 bytes for its last block fills one block, and of one
-- that leaves 56 or 63 bytes fills two; it ends with the length in bits, big-endian.
#guard [55, 56, 63].map (fun n => (Sha256.padding (as n) (64 + n)).size) == [64, 128, 128]
#guard (Sha256.padding .empty 300).toList.drop 56 == [0, 0, 0, 0, 0, 0, 0x09, 0x60]

-- The digest has 32 bytes, and its text 64 lowercase hex digits.
#guard (Sha256.digest (as 1000)).size == 32
#guard Sha256.toHex (ByteArray.mk #[0x00, 0x0f, 0xa0, 0xff]) == "000fa0ff"

-- The time is linear in the message's length: `n` and `4n` bytes.
#guard_msgs in
#eval scalesLinearly "SHA-256" 20000 (fourfold as) fun b => (Sha256.digest b).size == 32

end Strata.Dyn.Util.Sha256Test
