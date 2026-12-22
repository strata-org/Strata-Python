/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Arith

set_option autoImplicit false

/-!
# Properties of the powers with a modulus

`intPowModRef` is the plain definition of `pow(a, b, c)` for ints: Python's `a ** b % c` for an
exponent that is not negative, and for a negative exponent the power of the inverse of `a`
modulo `|c|`, found by a search of `[0, |c|)`.  The key theorems:

* `invMod_eq_find`: the extended Euclid's algorithm finds the inverse that the search finds.
* `intPowMod_eq`: `intPowMod` is `intPowModRef`; the top-level statement.
* `intSlotPowMod_eq`: `int`'s slot, which analyses on Dyn can call, is `intPowModRef` on the ints
  of its operands.
-/

namespace StrataPython.Dyn.Sem.Arith

open StrataPython.Dyn.Sem.Format

/-! ## The inverse modulo `m` -/

/-- The first result of `invModLoop r0 r1 s0 s1` is the gcd of `r0` and `r1`, by Euclid's
step `gcd r0 r1 = gcd r1 (r0 % r1)`. -/
private theorem invModLoop_gcd (r0 r1 : Nat) (s0 s1 : Int) :
    (invModLoop r0 r1 s0 s1).1 = Nat.gcd r0 r1 := by
  rw [invModLoop]
  split
  · rename_i h; simp [h]
  · rw [invModLoop_gcd, Nat.gcd_comm r1, ← Nat.gcd_rec, Nat.gcd_comm]
termination_by r1
decreasing_by exact Nat.mod_lt _ (by omega)

/-- `invModLoop` keeps the invariant that `m` divides `r - s * a` for both of its pairs `(r0,
s0)` and `(r1, s1)`, so it holds for the pair it returns. -/
private theorem invModLoop_dvd (m : Int) (a : Int) (r0 r1 : Nat) (s0 s1 : Int)
    (h0 : m ∣ (r0 : Int) - s0 * a) (h1 : m ∣ (r1 : Int) - s1 * a) :
    m ∣ ((invModLoop r0 r1 s0 s1).1 : Int) - (invModLoop r0 r1 s0 s1).2 * a := by
  rw [invModLoop]
  split
  · exact h0
  · apply invModLoop_dvd m a _ _ _ _ h1
    have hd : r1 * (r0 / r1) + r0 % r1 = r0 := Nat.div_add_mod r0 r1
    have hcast : ((r1 * (r0 / r1) + r0 % r1 : Nat) : Int) = (r0 : Int) := by rw [hd]
    have hd' : ((r0 % r1 : Nat) : Int) = (r0 : Int) - (r1 : Int) * ((r0 / r1 : Nat) : Int) := by
      push_cast at hcast; omega
    have hstep : ((r0 % r1 : Nat) : Int) - (s0 - ((r0 / r1 : Nat) : Int) * s1) * a =
        ((r0 : Int) - s0 * a) - ((r0 / r1 : Nat) : Int) * ((r1 : Int) - s1 * a) := by
      rw [hd']; grind
    rw [hstep]
    exact Int.dvd_sub h0 (Int.dvd_trans h1 (Int.dvd_mul_left _ _))
termination_by r1
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The loop that `invMod a m` runs gives the gcd `g` of `m` and `a`, and a coefficient `s` such
that `m` divides `g - s * (a % m)`. -/
private theorem invModLoop_spec (a m : Nat) :
    (invModLoop m (a % m) 0 1).1 = Nat.gcd m a ∧
    (m : Int) ∣ ((invModLoop m (a % m) 0 1).1 : Int) -
      (invModLoop m (a % m) 0 1).2 * ((a % m : Nat) : Int) := by
  refine ⟨?_, invModLoop_dvd _ _ _ _ _ _ (by simp) (by simp)⟩
  rw [invModLoop_gcd, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- An inverse that `invMod a m` returns is below `m`, and `a` times it is 1 modulo `m`. -/
private theorem invMod_some {a m x : Nat} (hm : 0 < m) (h : invMod a m = some x) :
    x < m ∧ a * x % m = 1 % m := by
  obtain ⟨_, hd⟩ := invModLoop_spec a m
  unfold invMod at h
  generalize invModLoop m (a % m) 0 1 = r at h hd
  obtain ⟨g, s⟩ := r
  simp only at h hd
  split at h
  · rename_i hg
    cases h
    have hm0 : (m : Int) ≠ 0 := by omega
    have hnn : 0 ≤ s % (m : Int) := Int.emod_nonneg _ hm0
    have hlt : s % (m : Int) < m := Int.emod_lt_of_pos _ (by omega)
    refine ⟨by omega, ?_⟩
    have h1 : (1 : Int) % m = (s * ((a : Int) % m)) % m := by
      rw [hg] at hd
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (by simpa using hd))
    have key : ((a * (s % (m : Int)).toNat % m : Nat) : Int) = ((1 % m : Nat) : Int) := by
      push_cast
      rw [Int.toNat_of_nonneg hnn, h1, Int.mul_emod, Int.emod_emod, Int.mul_comm,
        Int.mul_emod s, Int.emod_emod]
    exact_mod_cast key
  · simp at h

/-- When `invMod a m` finds no inverse, no `x` has `a * x` equal to 1 modulo `m`: the gcd of `m`
and `a` is not 1, and it divides `a * x % m`. -/
private theorem invMod_none {a m : Nat} (hm : 0 < m) (h : invMod a m = none) (x : Nat) :
    a * x % m ≠ 1 % m := by
  obtain ⟨hgcd, _⟩ := invModLoop_spec a m
  unfold invMod at h
  generalize invModLoop m (a % m) 0 1 = r at h hgcd
  obtain ⟨g, s⟩ := r
  simp only at h hgcd
  split at h
  · simp at h
  · rename_i hg
    intro hx
    apply hg
    rw [hgcd]
    have hdm : Nat.gcd m a ∣ m := Nat.gcd_dvd_left m a
    have hda : Nat.gcd m a ∣ a * x := Nat.dvd_trans (Nat.gcd_dvd_right m a) (Nat.dvd_mul_right a x)
    have hmod : Nat.gcd m a ∣ a * x % m := (Nat.dvd_mod_iff hdm).mpr hda
    rw [hx] at hmod
    by_cases hm1 : m = 1
    · subst hm1; simp
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod
      exact Nat.dvd_one.mp hmod

/-- Two inverses of `a` modulo `m` in `[0, m)` are equal: each is the product of `x`, `a` and
`y` modulo `m`. -/
private theorem inverse_unique {a m x y : Nat} (hx : x < m) (hy : y < m)
    (hax : a * x % m = 1 % m) (hay : a * y % m = 1 % m) : x = y := by
  have h1 : x % m = (x * (a * y)) % m := by
    rw [← Nat.mul_mod_mod, hay, Nat.mul_mod_mod, Nat.mul_one]
  have h2 : (x * (a * y)) % m = y % m := by
    rw [← Nat.mul_assoc, Nat.mul_comm x a, ← Nat.mod_mul_mod, hax, Nat.mod_mul_mod, Nat.one_mul]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at *
  omega

/-- For a modulus `m` above 0, `invMod a m` is the first `x` in `[0, m)` with `a * x` equal to 1
modulo `m`, or `none` when there is none: the inverse is unique in `[0, m)`. -/
public theorem invMod_eq_find {a m : Nat} (hm : 0 < m) :
    invMod a m = (List.range m).find? (fun x => a * x % m == 1 % m) := by
  cases hf : (List.range m).find? (fun x => a * x % m == 1 % m) with
  | none =>
    rw [List.find?_eq_none] at hf
    cases hi : invMod a m with
    | none => rfl
    | some x =>
      obtain ⟨hxm, hxa⟩ := invMod_some hm hi
      exact absurd (by simpa using hxa) (hf x (List.mem_range.mpr hxm))
  | some y =>
    have hpy := List.find?_some hf
    have hym := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at hpy
    cases hi : invMod a m with
    | none => exact absurd hpy (invMod_none hm hi y)
    | some x =>
      obtain ⟨hxm, hxa⟩ := invMod_some hm hi
      rw [inverse_unique hxm hym hxa hpy]

/-! ## `pow(a, b, c)` for ints -/

/-- The plain definition of `pow(a, b, c)` for ints: a zero modulus is a `ValueError`; an
exponent that is not negative gives `a ** b % c` (`Int.fmod` is Python's `%`); otherwise a modulus
of 1 or -1 gives 0, and a negative exponent takes the first `x` in `[0, |c|)` with `a * x` equal to
1 modulo `|c|`, and gives `x ** -b % c`, or a `ValueError` when there is no such `x`. -/
@[expose] public def intPowModRef (a b c : Int) : Except Failure Int :=
  if c = 0 then .error (valueError "pow() 3rd argument cannot be 0")
  else if 0 ≤ b then .ok ((a ^ b.toNat).fmod c)
  else if c.natAbs = 1 then .ok 0
  else
    match (List.range c.natAbs).find? (fun x : Nat => a * (x : Int) % (c.natAbs : Int) == 1) with
    | none => .error (valueError "base is not invertible for the given modulus")
    | some x => .ok (((x : Int) ^ b.natAbs).fmod c)

/-- A power modulo `m` depends only on the base modulo `m`; by induction on the exponent. -/
private theorem int_pow_emod (x : Int) (m : Int) (n : Nat) : (x % m) ^ n % m = x ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

/-- For a nonzero `c`, `x.fmod c` is the remainder of `x` by `|c|`, minus `|c|` when `c` is
negative and the remainder is not 0: the sign adjustment that `intPowMod` makes. -/
private theorem fmod_of_emod (x c : Int) (hc : c ≠ 0) :
    x.fmod c = (if c < 0 && (x % (c.natAbs : Int)) != 0 then x % (c.natAbs : Int) - c.natAbs
      else x % (c.natAbs : Int)) := by
  rw [Int.fmod_eq_emod]
  rcases Int.natAbs_eq c with h | h
  · have hpos : 0 ≤ c := by omega
    have hn : ¬ c < 0 := by omega
    rw [← h]; simp [hpos, hn]
  · have hneg : c < 0 := by omega
    have hn : ¬ 0 ≤ c := by omega
    conv => lhs; rw [h, Int.emod_neg]
    rw [← h]
    by_cases hz : x % (c.natAbs : Int) = 0
    · have hd : c ∣ x := by
        rw [h]; exact Int.neg_dvd.mpr (Int.dvd_of_emod_eq_zero hz)
      simp [hz, hd]
    · have hd : ¬ c ∣ x := by
        intro hd; apply hz; rw [h] at hd
        exact Int.emod_eq_zero_of_dvd (Int.neg_dvd.mp hd)
      simp [hz, hd, hn, hneg]
      omega

/-- The result that `intPowMod` builds from `Nat.powMod x n |c|` is `(x ^ n).fmod c`, for a
nonzero `c`. -/
private theorem adjust_eq (x n : Nat) (c : Int) (hc : c ≠ 0) :
    (if c < 0 && Nat.powMod x n c.natAbs != 0 then
      ((Nat.powMod x n c.natAbs : Nat) : Int) - c.natAbs
    else (Nat.powMod x n c.natAbs : Int)) = ((x : Int) ^ n).fmod c := by
  rw [fmod_of_emod _ _ hc, Nat.powMod_def]
  have h : ((x ^ n % c.natAbs : Nat) : Int) = (x : Int) ^ n % (c.natAbs : Int) := by
    push_cast; rfl
  have h0 : (x ^ n % c.natAbs != 0) = ((x : Int) ^ n % (c.natAbs : Int) != 0) := by
    have hiff : x ^ n % c.natAbs = 0 ↔ (x : Int) ^ n % (c.natAbs : Int) = 0 := by rw [← h]; omega
    exact Bool.eq_iff_iff.mpr (by simp only [bne_iff_ne, ne_eq, hiff])
  rw [h0, h]

/-- For a nonzero `c`, `fmod` by `c` depends only on the remainder by `|c|`. -/
private theorem fmod_congr {x y c : Int} (hc : c ≠ 0)
    (h : x % (c.natAbs : Int) = y % (c.natAbs : Int)) : x.fmod c = y.fmod c := by
  rw [fmod_of_emod _ _ hc, fmod_of_emod _ _ hc, h]

/-- `intPowMod` is its plain definition `intPowModRef`, for all ints: the power is the plain power
modulo `|c|`, Euclid's algorithm finds the inverse that the search finds, and the sign of the
result follows `c`. -/
public theorem intPowMod_eq (a b c : Int) : intPowMod a b c = intPowModRef a b c := by
  unfold intPowMod intPowModRef
  by_cases hc : c = 0
  · simp [hc]
  have hm0 : 0 < c.natAbs := by omega
  have hmi : (c.natAbs : Int) ≠ 0 := by omega
  simp only [beq_iff_eq, hc, ite_false]
  by_cases h1 : c.natAbs = 1
  · simp only [h1, ite_true]
    split
    · rw [fmod_of_emod _ _ hc, h1]; simp
    · rfl
  simp only [h1, ite_false]
  have hbase : 0 ≤ a % (c.natAbs : Int) := Int.emod_nonneg _ hmi
  by_cases hb : b < 0
  · have hb' : ¬ 0 ≤ b := by omega
    simp only [hb, hb', ite_true, ite_false]
    have hfind : invMod (a % (c.natAbs : Int)).toNat c.natAbs =
        (List.range c.natAbs).find? (fun x : Nat => a * (x : Int) % (c.natAbs : Int) == 1) := by
      rw [invMod_eq_find hm0]
      congr 1
      funext x
      have h1m : 1 % c.natAbs = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]
      have hprod : ((a % (c.natAbs : Int)).toNat * x % c.natAbs : Nat) =
          (a * (x : Int) % (c.natAbs : Int)).toNat := by
        have e : (((a % (c.natAbs : Int)).toNat * x % c.natAbs : Nat) : Int) =
            a * (x : Int) % (c.natAbs : Int) := by
          push_cast
          rw [Int.toNat_of_nonneg hbase, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        omega
      rw [hprod]
      have hnn : 0 ≤ a * (x : Int) % (c.natAbs : Int) := Int.emod_nonneg _ hmi
      cases hv : a * (x : Int) % (c.natAbs : Int) == 1 <;> simp at hv <;> simp [hv] <;> omega
    rw [hfind]
    cases (List.range c.natAbs).find? (fun x : Nat => a * (x : Int) % (c.natAbs : Int) == 1) with
    | none => rfl
    | some x =>
      dsimp only
      rw [adjust_eq _ _ _ hc]
  · have hb' : 0 ≤ b := by omega
    simp only [hb, hb', ite_true, ite_false]
    rw [adjust_eq _ _ _ hc]
    have hn : b.natAbs = b.toNat := by omega
    rw [hn]
    congr 1
    apply fmod_congr hc
    rw [← int_pow_emod a, Int.toNat_of_nonneg hbase]

/-- `int`'s slot for a power with a modulus, which analyses on Dyn can call, is `intPowModRef` on
the ints of its three numbers, and `none` when one of them is a float. -/
public theorem intSlotPowMod_eq (a b c : Num) : intSlotPowMod a b c =
    match a.toInt?, b.toInt?, c.toInt? with
    | some x, some y, some z => some (.int <$> intPowModRef x y z)
    | _, _, _ => none := by
  unfold intSlotPowMod
  rcases a.toInt? with _ | x <;> rcases b.toInt? with _ | y <;> rcases c.toInt? with _ | z <;>
    simp [intPowMod_eq]

end StrataPython.Dyn.Sem.Arith
