module

public import PerrinGrantham.LocalOrderBound

@[expose] public section

set_option autoImplicit false

/-!
# Grantham's question after Corollary 4.4 (Grantham 2001), for every fixed monic non-cyclotomic `f`

The number of Frobenius pseudoprimes `n ≤ X` with respect to `f` is at most
`X · exp(-(log X / (2 log log X)) (log log log X + ⅓ log log log log X))`, hence at most
`X ^ (1 - log₃ X / (2 log₂ X))`, for all sufficiently large `X` (depending on `f`).
Squarefreeness of `f` is not needed: if `disc f = 0` no `n > 1` passes the initial coprimality condition.
-/

noncomputable section

namespace PerrinI.Grantham

open Polynomial

/-- **Grantham's counting bound for Frobenius pseudoprimes** (unconditional). -/
theorem frobenius_pseudoprime_count (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, FrobeniusPseudoprime f n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate 2 X :=
  frobenius_pseudoprime_count_of_bound localOrderBound_proved f hf hnc

/-- **The same with Grantham's exponent**: `#N ≤ X^(1 - log₃X / (2 log₂X))` for large `X`. -/
theorem frobenius_pseudoprime_count_exponent (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, FrobeniusPseudoprime f n ∧ (n : ℝ) ≤ X) →
        (N.card : ℝ) ≤ X ^ (1 - Real.log (Real.log (Real.log X)) / (2 * Real.log (Real.log X))) := by
  obtain ⟨X₀, hX₀, hall⟩ := frobenius_pseudoprime_count f hf hnc
  set X₁ := max X₀ (Real.exp (Real.exp (Real.exp 1))) with hX₁
  refine ⟨X₁, lt_of_lt_of_le hX₀ (le_max_left _ _), fun X hX N hN => ?_⟩
  have hXe : Real.exp (Real.exp (Real.exp 1)) ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 < X := lt_of_lt_of_le (by
    have : (1 : ℝ) < Real.exp (Real.exp (Real.exp 1)) := Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    exact this) hXe
  have hX0 : 0 < X := by linarith
  -- u X ≥ 1 and v X > 0
  have hH : Real.exp (Real.exp 1) ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]; exact hXe
  have hHpos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hH
  have hv : Real.exp 1 ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hvpos : 0 < Real.log (Real.log X) := lt_of_lt_of_le (Real.exp_pos _) hv
  have hu : 1 ≤ Real.log (Real.log (Real.log X)) := by
    rw [Real.le_log_iff_exp_le hvpos]; exact hv
  have hrate := rate_two_le_grantham X hX1 hu hvpos
  exact (hall X ((le_max_left _ _).trans hX) N hN).trans hrate

/-- `rate 2 X < X^(1 - log₃X / (2 log₂X))` strictly once `log log log X > 1`. -/
theorem rate_two_lt_grantham (X : ℝ) (hX : 1 < X) (hu : 1 < Rankin.u X) (hv : 0 < Rankin.v X) :
    Rankin.rate 2 X < X ^ (1 - Rankin.u X / (2 * Rankin.v X)) := by
  have hX0 : 0 < X := by linarith
  unfold Rankin.rate
  rw [Real.rpow_def_of_pos hX0]
  have hlog : Real.log X = Rankin.H X := rfl
  have e : Real.log X * (1 - Rankin.u X / (2 * Rankin.v X)) =
      Real.log X + -(Rankin.H X * (Rankin.u X / (2 * Rankin.v X))) := by rw [hlog]; ring
  rw [e, Real.exp_add, Real.exp_log hX0]
  apply mul_lt_mul_of_pos_left _ hX0
  apply Real.exp_lt_exp.mpr
  have hH : 0 < Rankin.H X := Real.log_pos hX
  have hlu : 0 < Real.log (Rankin.u X) := Real.log_pos hu
  have h1 : Rankin.H X / (2 * Rankin.v X) * (Rankin.u X + Real.log (Rankin.u X) / 3) =
      Rankin.H X * (Rankin.u X / (2 * Rankin.v X)) +
        Rankin.H X / (2 * Rankin.v X) * (Real.log (Rankin.u X) / 3) := by ring
  have h2 : 0 < Rankin.H X / (2 * Rankin.v X) * (Real.log (Rankin.u X) / 3) := by positivity
  linarith

open Classical in
/-- **Grantham's conjecture (2001, p. 11), in the counting-function form of Corollary 4.4**: for every monic
`f ∈ ℤ[X]` that is not a product of cyclotomic polynomials (squarefreeness is not needed), the number of
Frobenius pseudoprimes `n ≤ y` with respect to `f` is **less than** `y ^ (1 - log log log y / (2 log log y))`
for all sufficiently large `y`. -/
theorem grantham_conjecture (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
      (((Finset.Icc 1 ⌊y⌋₊).filter (fun n => FrobeniusPseudoprime f n)).card : ℝ) <
        y ^ (1 - Real.log (Real.log (Real.log y)) / (2 * Real.log (Real.log y))) := by
  classical
  obtain ⟨X₀, hX₀, hall⟩ := frobenius_pseudoprime_count f hf hnc
  refine ⟨max X₀ (Real.exp (Real.exp (Real.exp 2))), fun y hy => ?_⟩
  have hye : Real.exp (Real.exp (Real.exp 2)) ≤ y := (le_max_right _ _).trans hy
  have hy1 : 1 < y := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos _)) hye
  have hy0 : 0 < y := by linarith
  have hH : Real.exp (Real.exp 2) ≤ Real.log y := by rw [Real.le_log_iff_exp_le hy0]; exact hye
  have hHpos : 0 < Real.log y := lt_of_lt_of_le (Real.exp_pos _) hH
  have hv : Real.exp 2 ≤ Real.log (Real.log y) := by rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hvpos : 0 < Real.log (Real.log y) := lt_of_lt_of_le (Real.exp_pos _) hv
  have hu : 2 ≤ Real.log (Real.log (Real.log y)) := by rw [Real.le_log_iff_exp_le hvpos]; exact hv
  have hcount := hall y ((le_max_left _ _).trans hy) ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => FrobeniusPseudoprime f n))
    (by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      refine ⟨hn.2, ?_⟩
      have : (n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hn.1.2
      exact this.trans (Nat.floor_le hy0.le))
  exact lt_of_le_of_lt hcount (rate_two_lt_grantham y hy1 (by
    show 1 < Real.log (Real.log (Real.log y)); linarith) hvpos)

end PerrinI.Grantham

end

#print axioms PerrinI.Grantham.frobenius_pseudoprime_count
#print axioms PerrinI.Grantham.frobenius_pseudoprime_count_exponent
#print axioms PerrinI.Grantham.grantham_conjecture
