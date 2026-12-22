module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Counting `h`-th roots of unity modulo an odd integer

`r_h(b) = #{z mod b : z^h = 1} ≤ h ^ ω(b)` for odd `b ≥ 1` and `h ≥ 1`.
(Used in the counting argument with `b` an odd order `d_p | p^2 + p + 1`.)
-/

namespace PerrinI

open Finset

/-- The number of `h`-th roots of unity in `ZMod b` (for `b ≠ 0`). -/
noncomputable def rootsCount (b h : ℕ) [NeZero b] : ℕ :=
  (univ.filter (fun z : ZMod b => z ^ h = 1)).card

/-- Roots of unity are units: count them in the unit group. -/
theorem rootsCount_eq_units (b h : ℕ) [NeZero b] (hh : 0 < h) :
    rootsCount b h = (univ.filter (fun u : (ZMod b)ˣ => u ^ h = 1)).card := by
  classical
  unfold rootsCount
  symm
  apply Finset.card_bij (fun (u : (ZMod b)ˣ) _ => (u : ZMod b))
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  · intro u _ v _ huv
    exact Units.ext huv
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have hunit : IsUnit z := by
      refine isUnit_iff_exists_inv.mpr ⟨z ^ (h - 1), ?_⟩
      rw [← pow_succ']
      rwa [Nat.sub_add_cancel hh]
    refine ⟨hunit.unit, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    apply Units.ext
    simp [hz]

/-- For an odd prime power, the unit group is cyclic, so there are at most `h` roots. -/
theorem rootsCount_prime_pow_le (p k h : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hh : 0 < h) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rootsCount (p ^ k) h ≤ h := by
  classical
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rootsCount_eq_units _ _ hh]
  haveI := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  convert IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ k))ˣ) hh

/-- Multiplicativity under the Chinese remainder theorem. -/
theorem rootsCount_mul (m n h : ℕ) [NeZero m] [NeZero n] (hmn : m.Coprime n) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    rootsCount (m * n) h = rootsCount m h * rootsCount n h := by
  classical
  haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  unfold rootsCount
  rw [← Finset.card_product]
  apply Finset.card_bij (fun (z : ZMod (m * n)) _ => ZMod.chineseRemainder hmn z)
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_product] at hz ⊢
    have := congrArg (ZMod.chineseRemainder hmn) hz
    rw [map_pow, map_one] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro a _ b _ hab
    exact (ZMod.chineseRemainder hmn).injective hab
  · intro y hy
    simp only [mem_filter, mem_univ, true_and, mem_product] at hy
    refine ⟨(ZMod.chineseRemainder hmn).symm y, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    apply (ZMod.chineseRemainder hmn).injective
    rw [map_pow, map_one, RingEquiv.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

/-- Main bound: for odd `b ≥ 1`, `r_h(b) ≤ h ^ ω(b)`. -/
theorem rootsCount_le (h : ℕ) (hh : 0 < h) :
    ∀ b : ℕ, (hb : 0 < b) → Odd b →
      haveI : NeZero b := ⟨hb.ne'⟩
      rootsCount b h ≤ h ^ b.primeFactors.card := by
  intro b
  induction b using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hb hodd
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hodd with ⟨t, ht⟩
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      omega
    have h1 := rootsCount_prime_pow_le p k h hp hp2 hh
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
    exact h1
  | zero =>
    intro hb; exact absurd hb (lt_irrefl 0)
  | one =>
    intro _ _
    classical
    simp only [rootsCount, Nat.primeFactors_one, Finset.card_empty, pow_zero]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  | coprime a b ha hb hab iha ihb =>
    intro hab0 hodd
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    haveI : NeZero a := ⟨ha0.ne'⟩
    haveI : NeZero b := ⟨hb0.ne'⟩
    have hoa : Odd a := Nat.Odd.of_mul_left hodd
    have hob : Odd b := Nat.Odd.of_mul_right hodd
    rw [rootsCount_mul a b h hab, Nat.Coprime.primeFactors_mul hab,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab), pow_add]
    exact Nat.mul_le_mul (iha ha0 hoa) (ihb hb0 hob)

end PerrinI

#print axioms PerrinI.rootsCount_le

namespace PerrinI

open Finset

/-- Interval count (the "block" step): an interval of `e` consecutive integers contains at most `r_h(e)`
integers `x` with `x ^ h ≡ 1 (mod e)`. -/
theorem interval_roots_le (e h : ℕ) [NeZero e] (a : ℕ) :
    ((Finset.Ico a (a + e)).filter (fun x : ℕ => ((x : ZMod e) ^ h = 1))).card ≤ rootsCount e h := by
  classical
  unfold rootsCount
  apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod e))
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq, mem_Ico, mem_univ, true_and] at hx ⊢
    exact hx.2
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_setOf_eq, mem_Ico] at hx hy
    have hmod : x % e = y % e := by
      have := (ZMod.natCast_eq_natCast_iff' x y e).mp hxy
      exact this
    have hx' : x = a + (x - a) := by omega
    have hy' : y = a + (y - a) := by omega
    -- two integers in an interval of length e with the same residue are equal
    rcases Nat.lt_or_ge x y with h | h
    · exfalso
      have hdvd : e ∣ y - x := (Nat.modEq_iff_dvd' h.le).mp hmod
      have hpos : 0 < y - x := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · exact h'.symm
      · exfalso
        have hdvd : e ∣ x - y := (Nat.modEq_iff_dvd' h'.le).mp hmod.symm
        have hpos : 0 < x - y := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega

end PerrinI

#print axioms PerrinI.interval_roots_le
