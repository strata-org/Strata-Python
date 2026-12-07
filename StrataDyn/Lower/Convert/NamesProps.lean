/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Names

set_option autoImplicit false

/-!
# The conversion's names do not collide

The names `StrataDyn/Lower/Convert/Names.lean` gives are injective escapes, and a clause's message
is written in its labels injectively.  The key theorems:

* `valueName_inj` and `stateVarLocal_inj`: distinct values, and distinct state variables, have
  distinct Core locals (blocks and functions too, by the same escape);
* `outputName_ne_valueName`, `stateVarLocal_ne_valueName`, `stateVarLocal_ne_outputName` and
  `mkOld_ne_valueName`: no value is named like the output parameter, a state variable's local or
  an `old` copy, and no state variable's local like the output;
* `escapedChars_head`: an escaped name is empty or starts with a segment marker, the fact the
  disjointness theorems rest on;
* `escapedChars_append_bang`, `inProcedure_inj` and `blockLabel_inj`: a procedure's name ends at
  the first bare `!` after it, so labels, a block's among them, are unique across the program;
* `messageText_inj`: two messages have one label text only if they are one.

They are theorems of the names, kept apart from the definitions, which the emitter and the
labels read.
-/

namespace Strata.Dyn

public section

namespace Convert

open Lambda

/-- Two values have one Core local only if they are one: `valueName` is the injective
`Name.escaped`. -/
theorem valueName_inj {x y : Name} (h : valueName x = valueName y) : x = y := Name.escaped_inj h

/-- Two blocks have one Core label only if they are one: `labelName` is the injective
`Name.escaped`. -/
private theorem labelName_inj {x y : Name} (h : labelName x = labelName y) : x = y := Name.escaped_inj h

/-- Two functions have one Core procedure only if they are one: `procedureName` is the
injective `Name.escaped`. -/
private theorem procedureName_inj {x y : Name} (h : procedureName x = procedureName y) : x = y :=
  Name.escaped_inj h

/-- An escaped name is empty or starts with a segment marker, `.` or `#`. -/
theorem escapedChars_head : ∀ n : Name,
    Name.escapedChars n = [] ∨ ∃ r, Name.escapedChars n = '.' :: r ∨ Name.escapedChars n = '#' :: r
  | .base => .inl rfl
  | .num n i => by
    rcases escapedChars_head n with h | ⟨r, h | h⟩ <;>
      simp only [Name.escapedChars, h, List.nil_append, List.cons_append]
    · exact .inr ⟨_, .inr rfl⟩
    · exact .inr ⟨_, .inl rfl⟩
    · exact .inr ⟨_, .inr rfl⟩
  | .str n s => by
    rcases escapedChars_head n with h | ⟨r, h | h⟩ <;>
      simp only [Name.escapedChars, h, List.nil_append, List.cons_append]
    · exact .inr ⟨_, .inl rfl⟩
    · exact .inr ⟨_, .inl rfl⟩
    · exact .inr ⟨_, .inr rfl⟩

/-- No value is named like the output parameter. -/
theorem outputName_ne_valueName (n : Name) : outputName ≠ valueName n := by
  intro h
  have h' := congrArg String.toList h
  simp only [outputName, valueName, Name.escaped, String.toList_ofList] at h'
  rcases escapedChars_head n with h0 | ⟨r, h1 | h1⟩ <;> simp_all

/-- Two state variables have one local only if they are one. -/
theorem stateVarLocal_inj {x y : String} (h : stateVarLocal x = stateVarLocal y) : x = y := by
  have h' := congrArg String.toList h
  simp only [stateVarLocal, String.toList_append, List.append_cancel_left_eq] at h'
  exact String.ext h'

/-- No value and not the output is named like a state variable: an escaped name is empty or
starts with `.` or `#`, and the prefix starts with `$`. -/
theorem stateVarLocal_ne_valueName (x : String) (n : Name) : stateVarLocal x ≠ valueName n := by
  intro h
  have h' := congrArg String.toList h
  simp only [stateVarLocal, stateVarPrefix, valueName, Name.escaped, String.toList_append,
    String.toList_ofList] at h'
  rcases escapedChars_head n with h0 | ⟨r, h1 | h1⟩ <;> simp_all

/-- No state variable's local is the output parameter. -/
theorem stateVarLocal_ne_outputName (x : String) : stateVarLocal x ≠ outputName := by
  intro h
  have h' := congrArg (fun s => s.toList.head?) h
  simp only [stateVarLocal, stateVarPrefix, outputName, String.toList_append] at h'
  simp at h'

/-- No value is named like an `old` copy: an escaped name is empty or starts with `.` or `#`. -/
theorem mkOld_ne_valueName (s : String) (n : Name) :
    (Core.CoreIdent.mkOld s).name ≠ valueName n := by
  intro h
  have h' := congrArg String.toList h
  simp only [Core.CoreIdent.mkOld, Core.CoreIdent.oldStr, valueName, Name.escaped,
    String.toList_append, String.toList_ofList] at h'
  rcases escapedChars_head n with h0 | ⟨r, h1 | h1⟩ <;> simp_all

/-! ## Labels unique across the program -/

/-- The characters before the first `!` that the escape `'` does not precede, and those after it,
if there is such a `!`. -/
private def splitBang : List Char → Option (List Char × List Char)
  | [] => none
  | '\'' :: c :: rest => (splitBang rest).map fun (a, b) => ('\'' :: c :: a, b)
  | '!' :: rest => some ([], rest)
  | c :: rest => (splitBang rest).map fun (a, b) => (c :: a, b)

/-- A character other than `'` and `!` is kept before the split. -/
private theorem splitBang_cons {c : Char} (h₁ : c ≠ '\'') (h₂ : c ≠ '!') (rest : List Char) :
    splitBang (c :: rest) = (splitBang rest).map fun (a, b) => (c :: a, b) := by
  rcases rest with _ | ⟨d, rest⟩ <;> simp [splitBang, h₁]

/-- What `escapeChars` writes is kept before the split: a mark only after the escape. -/
private theorem splitBang_escapeChars : ∀ (s r : List Char),
    splitBang (Name.escapeChars s ++ r) = (splitBang r).map fun (a, b) => (Name.escapeChars s ++ a, b)
  | [], r => by simp [Name.escapeChars]
  | c :: s, r => by
    by_cases hc : Name.isMark c = true
    · simp only [Name.escapeChars, hc, ↓reduceIte, List.cons_append, splitBang,
        splitBang_escapeChars s r, Option.map_map]
      rfl
    · have h₁ : c ≠ '\'' := by rintro rfl; exact hc (by decide)
      have h₂ : c ≠ '!' := by rintro rfl; exact hc (by decide)
      simp only [Name.escapeChars, hc, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        splitBang_cons h₁ h₂, splitBang_escapeChars s r, Option.map_map]
      rfl

/-- Characters none of which is `'` or `!` are kept before the split. -/
private theorem splitBang_plain : ∀ (l r : List Char), (∀ c ∈ l, c ≠ '\'' ∧ c ≠ '!') →
    splitBang (l ++ r) = (splitBang r).map fun (a, b) => (l ++ a, b)
  | [], r, _ => by simp
  | c :: l, r, h => by
    obtain ⟨⟨h₁, h₂⟩, hl⟩ := List.forall_mem_cons.mp h
    simp only [List.cons_append, splitBang_cons h₁ h₂, splitBang_plain l r hl, Option.map_map]
    rfl

/-- What `escapedChars` writes is kept before the split. -/
private theorem splitBang_escapedChars : ∀ (n : Name) (r : List Char),
    splitBang (Name.escapedChars n ++ r) =
      (splitBang r).map fun (a, b) => (Name.escapedChars n ++ a, b)
  | .base, r => by simp [Name.escapedChars]
  | .num n i, r => by
    have hd : ∀ c ∈ '#' :: Nat.toDigits 10 i, c ≠ '\'' ∧ c ≠ '!' := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
        exact ⟨by rintro rfl; exact absurd this (by decide), by rintro rfl; exact absurd this (by decide)⟩
    simp only [Name.escapedChars, List.append_assoc, splitBang_escapedChars n,
      splitBang_plain _ r hd, Option.map_map]
    rfl
  | .str n s, r => by
    simp only [Name.escapedChars, List.append_assoc, splitBang_escapedChars n, List.cons_append,
      splitBang_cons (by decide : '.' ≠ '\'') (by decide : '.' ≠ '!'), splitBang_escapeChars,
      Option.map_map]
    rfl

/-- **A procedure's name ends at the first bare `!` after it**: an escaped name, then `!`, is read
back, so a label in a procedure (`inProcedure`) names the procedure and its label within it. -/
theorem escapedChars_append_bang {f g : Name} {xs ys : List Char}
    (h : Name.escapedChars f ++ '!' :: xs = Name.escapedChars g ++ '!' :: ys) : f = g ∧ xs = ys := by
  have h' := congrArg splitBang h
  simp only [splitBang_escapedChars, splitBang, Option.map_some, List.append_nil,
    Option.some.injEq, Prod.mk.injEq] at h'
  exact ⟨Name.escaped_inj (congrArg String.ofList h'.1), h'.2⟩

/-! ## Clause messages in labels -/

/-- The value of a hexadecimal digit `hexDigit` writes. -/
private def hexValue : Char → Nat
  | '0' => 0
  | '1' => 1
  | '2' => 2
  | '3' => 3
  | '4' => 4
  | '5' => 5
  | '6' => 6
  | '7' => 7
  | '8' => 8
  | '9' => 9
  | 'a' => 10
  | 'b' => 11
  | 'c' => 12
  | 'd' => 13
  | 'e' => 14
  | 'f' => 15
  | _ => 0

/-- `hexValue` reads back each digit below 16 that `hexDigit` writes. -/
private theorem hexValue_hexDigit : ∀ n, n < 16 → hexValue (hexDigit n) = n := by decide

/-- No hexadecimal digit is `u`, the mark of the wide escape. -/
private theorem hexDigit_ne_u (n : Nat) : hexDigit n ≠ 'u' := by
  unfold hexDigit
  split <;> decide

/-- A clause's message from the characters its label writes (`messageChars`): each `%u` and the
four digits after it, and each other `%` and the two after it, as the character of that code. -/
private def unescapeMessage : List Char → List Char
  | '%' :: 'u' :: a :: b :: c :: d :: rest =>
    Char.ofNat (((hexValue a * 16 + hexValue b) * 16 + hexValue c) * 16 + hexValue d) ::
      unescapeMessage rest
  | '%' :: h :: l :: rest => Char.ofNat (hexValue h * 16 + hexValue l) :: unescapeMessage rest
  | c :: rest => c :: unescapeMessage rest
  | [] => []

/-- A character other than `%` is read back as itself, before the rest is read. -/
private theorem unescapeMessage_cons {c : Char} (h : c ≠ '%') (rest : List Char) :
    unescapeMessage (c :: rest) = c :: unescapeMessage rest := by
  rcases rest with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp [unescapeMessage, h]

/-- A character escaped, its code below `0x10000`, is read back as itself, before the rest is
read: `%` and two hexadecimal digits, or `%u` and four. -/
private theorem unescapeMessage_percentChars {c : Char} (h : c.toNat < 0x10000) (rest : List Char) :
    unescapeMessage (percentChars c ++ rest) = c :: unescapeMessage rest := by
  unfold percentChars
  split
  · have h1 : c.toNat / 16 < 16 := by omega
    have h2 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      unescapeMessage.eq_2 _ _ _ (by intros; simp_all [hexDigit_ne_u])]
    simp only [hexValue_hexDigit _ h1, hexValue_hexDigit _ h2]
    rw [show c.toNat / 16 * 16 + c.toNat % 16 = c.toNat by omega, Char.ofNat_toNat]
  · have h1 : c.toNat / 4096 < 16 := by omega
    have h2 : c.toNat / 256 % 16 < 16 := Nat.mod_lt _ (by decide)
    have h3 : c.toNat / 16 % 16 < 16 := Nat.mod_lt _ (by decide)
    have h4 : c.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [List.cons_append, List.nil_append, unescapeMessage, hexValue_hexDigit _ h1,
      hexValue_hexDigit _ h2, hexValue_hexDigit _ h3, hexValue_hexDigit _ h4]
    rw [show ((c.toNat / 4096 * 16 + c.toNat / 256 % 16) * 16 + c.toNat / 16 % 16) * 16 +
      c.toNat % 16 = c.toNat by omega, Char.ofNat_toNat]

/-- Every character a label escapes has a code below `0x10000`, so the escape writes it. -/
private theorem toNat_lt_of_escaped {c : Char} {cs : List Char}
    (h : (escapedInLabel c || (c == ' ' && cs.isEmpty)) = true) : c.toNat < 0x10000 := by
  simp only [escapedInLabel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true,
    List.isEmpty_iff] at h
  rcases h with (((((((rfl | rfl) | rfl) | h) | h) | rfl) | rfl) | ⟨rfl, -⟩) <;>
    first | decide | omega

/-- **A label's message reads back**: `unescapeMessage` undoes `messageChars`. -/
private theorem unescapeMessage_messageChars : ∀ cs : List Char, unescapeMessage (messageChars cs) = cs
  | [] => rfl
  | c :: cs => by
    simp only [messageChars]
    split
    · next h => rw [unescapeMessage_percentChars (toNat_lt_of_escaped h),
        unescapeMessage_messageChars cs]
    · next h =>
      have hc : c ≠ '%' := by
        rintro rfl
        simp [escapedInLabel] at h
      rw [List.singleton_append, unescapeMessage_cons hc, unescapeMessage_messageChars cs]

/-- **Two messages have one label text only if they are one**, so a label names its message. -/
theorem messageText_inj {x y : String} (h : messageText x = messageText y) : x = y := by
  have h' := congrArg (fun s => unescapeMessage s.toList) h
  simp only [messageText, String.toList_ofList, unescapeMessage_messageChars] at h'
  exact String.ext h'

/-- `unescapeMessage` undoes `siteChars` before what follows it. -/
private theorem unescapeMessage_siteChars_append : ∀ a b : List Char,
    unescapeMessage (siteChars a ++ b) = a ++ unescapeMessage b
  | [], _ => rfl
  | c :: a, b => by
    simp only [siteChars, List.append_assoc]
    split
    · next h => rw [unescapeMessage_percentChars (toNat_lt_of_escaped (cs := a) (by simp [h])),
        unescapeMessage_siteChars_append a b, List.cons_append]
    · next h =>
      have hc : c ≠ '%' := by
        rintro rfl
        simp [escapedInLabel] at h
      rw [List.singleton_append, unescapeMessage_cons hc, unescapeMessage_siteChars_append a b,
        List.cons_append]

/-- **Labels are unique across the program**: two statements' labels are one only if their
procedures and their labels within them are. -/
theorem inProcedure_inj {f g : Name} {l m : String} (h : inProcedure f l = inProcedure g m) :
    f = g ∧ l = m := by
  have h' := congrArg String.toList h
  simp only [inProcedure, siteText, procedureName, Name.escaped, String.toList_append,
    String.toList_ofList, List.append_assoc] at h'
  have hd := congrArg unescapeMessage h'
  rw [unescapeMessage_siteChars_append, unescapeMessage_siteChars_append] at hd
  obtain ⟨rfl, -⟩ := escapedChars_append_bang (f := f) (g := g)
    (by simpa [unescapeMessage_cons (show '!' ≠ '%' by decide)] using hd)
  exact ⟨rfl, String.ext (List.append_cancel_left h' |> fun h => by simpa using h)⟩

/-- **Block labels are unique across the program**, and so are the checks Core's loop cut names
after them: two blocks' labels are one only if their functions and their names are. -/
theorem blockLabel_inj {f g b c : Name} (h : blockLabel f b = blockLabel g c) : f = g ∧ b = c :=
  (inProcedure_inj h).imp_right labelName_inj

end Convert

end

end Strata.Dyn
