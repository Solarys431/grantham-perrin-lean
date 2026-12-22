module

public import PerrinGrantham
public import SharpApply

@[expose] public section

set_option autoImplicit false

/-!
# Solutions for the statements of the counting manuscript

The statement and proof modules are built separately. This module imports the
mathematical development and never imports Challenge.
-/

namespace GranthamPerrinAudit

open Polynomial PerrinI PerrinI.Grantham

open Classical in
/-- Theorem 1. Count odd composites for one fixed monic integral polynomial.
The product of cyclotomic polynomials allows repetitions and the empty product.
The middle count retains only the initial checks and factorization step. -/
theorem fixed_polynomial (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      let I := Finset.Icc 1 ⌊X⌋₊
      let F := I.filter (fun n => FrobeniusPseudoprime f n)
      let A := I.filter (fun n => PassesFactorization f n ∧ ¬ n.Prime)
      (F.card : ℝ) ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ Rankin.rate 2 X ∧
        Rankin.rate 2 X < X ^ (1 - Real.log (Real.log (Real.log X)) /
          (2 * Real.log (Real.log X))) := by
  classical
  obtain ⟨X₀,hX₀,hall⟩ := grantham_count_of_bound localOrderBound_proved f hf hnc
  refine ⟨max X₀ (Real.exp (Real.exp (Real.exp 2))), lt_of_lt_of_le hX₀ (le_max_left _ _), ?_⟩
  intro y hy
  have hye : Real.exp (Real.exp (Real.exp 2)) ≤ y := (le_max_right _ _).trans hy
  have hy1 : 1 < y := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hye
  have hy0 : 0 < y := by linarith
  have hH : Real.exp (Real.exp 2) ≤ Real.log y := by rw [Real.le_log_iff_exp_le hy0]; exact hye
  have hHpos : 0 < Real.log y := lt_of_lt_of_le (Real.exp_pos _) hH
  have hv : Real.exp 2 ≤ Real.log (Real.log y) := by rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hvpos : 0 < Real.log (Real.log y) := lt_of_lt_of_le (Real.exp_pos _) hv
  have hu : 2 ≤ Real.log (Real.log (Real.log y)) := by rw [Real.le_log_iff_exp_le hvpos]; exact hv
  let I := Finset.Icc 1 ⌊y⌋₊
  let F := I.filter (fun n => FrobeniusPseudoprime f n)
  let A := I.filter (fun n => PassesFactorization f n ∧ ¬ n.Prime)
  have incl : F ⊆ A := by
    intro n hn
    obtain ⟨hI,hprob,hcomp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hI,passesFactorization_of_probablePrime f n hprob,hcomp⟩
  have count := hall y ((le_max_left _ _).trans hy) A (by
    intro n hn
    obtain ⟨hI, hfac, hcomp⟩ := Finset.mem_filter.mp hn
    have le : (n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hI).2
    exact ⟨hfac,hcomp,le.trans (Nat.floor_le hy0.le)⟩)
  have cmp : (F.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_le_card incl
  exact ⟨cmp,count,rate_two_lt_grantham y hy1 (by
    show 1 < Real.log (Real.log (Real.log y)); linarith) hvpos⟩

/-- Theorem 2. Bound every finite set of odd composites of acceptable
Perrin signature I below X (inclusive), without a quadratic-form filter.
This is an upper bound only; it does not assert existence or nonexistence. -/
theorem perrin_signature_I :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
      ∀ N : Finset ℕ,
        (∀ n ∈ N,
          PerrinSignatureI n ∧ (n : ℝ) ≤ X) →
        (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  exact PerrinI.Sharp.signature_rarity

/-- The order is exact on each of the three distinct roots. The power may vary with p. -/
def exactPrimes (d : ℕ) : Set ℕ := {p : ℕ | Nat.Prime p ∧
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K) (w : ℕ),
    x^3 = x+1 ∧ y^3 = y+1 ∧ z^3 = z+1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x^w = y ∧ y^w = z ∧ z^w = x ∧ orderOf x = d ∧ orderOf y = d ∧ orderOf z = d}

private theorem primes_eq (d : ℕ) : exactPrimes d = PerrinI.Sharp.primesAt d := by
  ext p
  exact PerrinI.Sharp.mem_exact.symm

theorem sharp_count (d : ℕ) :
    (exactPrimes d).Finite ∧
    ((exactPrimes d).ncard : ℝ) ≤
      (2:ℝ)^((d.primeFactors.filter (fun q => q % 3 = 1)).card - 1) *
        ((d.sqrt : ℝ)*Real.log 2) / Real.log d.sqrt := by
  rw [primes_eq]
  exact PerrinI.Sharp.sharp_fibre d

theorem excluded_91 : exactPrimes 91 = ∅ := by
  rw [primes_eq]
  exact PerrinI.Sharp.no_order_91

theorem positive_13 : 3 ∈ exactPrimes 13 := by
  rw [primes_eq]
  exact PerrinI.Sharp.three_at_thirteen

theorem constant_one (d : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ exactPrimes d) :
    (S.card : ℝ) ≤ (3:ℝ)^d.primeFactors.card * Real.sqrt d := by
  classical
  rw [primes_eq] at hS
  have hf : ∀ p ∈ S, PerrinI.Sharp.Fibre d p := hS
  choose! wit hw using fun p hp => (hf p hp).2.2
  have e := PerrinI.Sharp.multiplicity_one S wit (fun p hp => ⟨(hf p hp).1, hw p hp⟩) d hd
  rw [Finset.filter_true_of_mem (fun p hp => (hf p hp).2.1), one_mul,
    show (3:ℝ)/2 - 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at e
  exact e

end GranthamPerrinAudit

#print axioms GranthamPerrinAudit.fixed_polynomial
#print axioms GranthamPerrinAudit.perrin_signature_I
#print axioms GranthamPerrinAudit.sharp_count
#print axioms GranthamPerrinAudit.excluded_91
#print axioms GranthamPerrinAudit.positive_13
#print axioms GranthamPerrinAudit.constant_one
