/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataDyn.Util.Sha256
meta import StrataPythonTest.Util.Python

/-! # SHA-256 against Python's `hashlib`

`StrataDyn/Util/Sha256.lean` in the StrataDyn package gives the same digest as `hashlib.sha256` for every prefix, of length
0 to 200, of a message whose bytes vary, for a message of 4 MB, and for one million bytes of "a",
whose digest FIPS 180-4 gives. The messages are written to files that Python reads, so that both
hash the same bytes. -/

namespace StrataPython.Sha256ExtraTest

open StrataPython (withPython)
open Strata.Dyn.Util

meta section

/-- `n` bytes of a linear congruential sequence: they take every value and don't repeat in a short
period. -/
def varied (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt32 := 12345
  for _ in [0:n] do
    x := x * 1103515245 + 12345
    out := out.push (x >>> 16).toUInt8
  return out

/-- The digests that `hashlib` gives for the prefixes of the file `path` of the lengths `lengths`,
one per line. -/
def hashlibDigests (python path : System.FilePath) (lengths : List Nat) : IO (List String) := do
  let out ← IO.Process.output { cmd := python.toString, args := #["-c",
    "import hashlib, sys\n" ++
    "data = open(sys.argv[1], 'rb').read()\n" ++
    "for n in sys.argv[2:]:\n" ++
    "  print(hashlib.sha256(data[:int(n)]).hexdigest())",
    path.toString] ++ (lengths.map toString).toArray }
  unless out.exitCode == 0 do throw <| .userError s!"hashlib failed: {out.stderr}"
  return (out.stdout.splitOn "\n").filter (!·.isEmpty)

/-- Fails unless our digests of the prefixes of `msg` of the lengths `lengths` are `hashlib`'s. -/
def agree (python dir : System.FilePath) (what : String) (msg : ByteArray) (lengths : List Nat) :
    IO Unit := do
  let path := dir / s!"{what}.bin"
  IO.FS.writeBinFile path msg
  let theirs ← hashlibDigests python path lengths
  let ours := lengths.map fun n => Sha256.hex (msg.extract 0 n)
  unless theirs == ours do
    let bad := (lengths.zip (ours.zip theirs)).filter (fun (_, o, t) => o != t) |>.map (·.1)
    throw <| .userError s!"{what}: SHA-256 differs from hashlib's for the lengths {bad}"

end

#eval show IO Unit from withPython fun python => IO.FS.withTempDir fun dir => do
  -- Every length from 0 to 200.
  agree python dir "prefixes" (varied 200) (List.range 201)
  -- 4 MB.
  let big := 4 * 1024 * 1024
  agree python dir "four-megabytes" (varied big) [big]
  -- One million bytes of "a", FIPS 180-4's vector.
  let million := ByteArray.mk (Array.replicate 1000000 97)
  agree python dir "million-a" million [1000000]
  unless Sha256.hex million == "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" do
    throw <| .userError "million-a: not FIPS 180-4's digest"

end StrataPython.Sha256ExtraTest
