/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Util.Sha256

set_option autoImplicit false

/-!
# The SHA-256 digest has 32 bytes, and its text 64 digits

* `digest_size`: the digest of every message has 32 bytes.
* `hex_length`: the text of every digest (`hex`) has 64 characters.
-/

namespace Strata.Dyn.Util.Sha256

public section

/-- The eight words of every hash, written out, are 32 bytes. -/
private theorem State.toBytes_size (st : State) : st.toBytes.size = 32 := by
  simp [State.toBytes, pushWord]
  rfl

/-- The SHA-256 digest of every message has 32 bytes. -/
theorem digest_size (msg : ByteArray) : (digest msg).size = 32 := State.toBytes_size _

/-- Writing the bytes `l` after the text `s`, two hex digits per byte, adds two characters per
byte. -/
private theorem foldl_hex_length (l : List UInt8) (s : String) :
    (l.foldl (fun s (x : UInt8) => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 0xF))) s).length =
      s.length + 2 * l.length := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih => simp only [List.foldl, ih, String.length_push, List.length_cons]; omega

/-- The hex text of the bytes `b` has two characters per byte. -/
private theorem toHex_length (b : ByteArray) : (toHex b).length = 2 * b.size := by
  rw [toHex, ← Array.foldl_toList, foldl_hex_length, Array.length_toList]
  simp only [String.length_empty, Nat.zero_add, ByteArray.size_data]

/-- The hex text of the SHA-256 digest of every message has 64 characters. -/
theorem hex_length (msg : ByteArray) : (hex msg).length = 64 := by
  simp [hex, toHex_length, digest_size]

end

end Strata.Dyn.Util.Sha256
