module

public import PerrinGrantham.OrdiniLocali

@[expose] public section

set_option autoImplicit false

/-!
# Grantham's counting conjecture (Grantham 2001, after Cor. 4.4) for a fixed non-cyclotomic monic `f`

`LocalOrderBound` is the one remaining analytic input: the primes sharing a local order `b` are `O(b)`
(via `Res(minpoly α, X^b - 1)`). Given it, the composite `n ≤ X` passing the initial coprimality and the
factorization step of Grantham's test (in particular all Frobenius pseudoprimes) are at most `rate 2 X`, and
`rate 2 X ≤ X ^ (1 - log₃ X / (2 log₂ X))`, which is the bound Grantham asked for.
-/

noncomputable section

namespace PerrinI.Grantham

open Polynomial Finset

/-- The remaining input: primes with a given local order are `O(b)`. -/
def LocalOrderBound : Prop :=
  ∀ (f : ℤ[X]), f.Monic → ∀ α : ℂ, aeval α f = 0 → (∀ k, 0 < k → α ^ k ≠ 1) →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ b : ℕ, 0 < b → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ ¬ (p : ℤ) ∣ f.eval 0) →
      ((s.filter (fun p => localOrder α p = b)).card : ℝ) ≤ K * b

theorem rate_nonneg (X : ℝ) (hX : 0 ≤ X) : 0 ≤ Rankin.rate 2 X := by
  unfold Rankin.rate; positivity

/-- **Rarity of composites passing Grantham's factorization step**, for monic non-cyclotomic `f`. -/
theorem grantham_count_of_bound (HB : LocalOrderBound) (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, PassesFactorization f n ∧ ¬ n.Prime ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate 2 X := by
  classical
  by_cases h0 : f.eval 0 = 0
  · -- no `n > 1` is coprime to `f(0) disc f = 0`
    refine ⟨2, by norm_num, fun X hX N hN => ?_⟩
    have hempty : N = ∅ := by
      apply eq_empty_of_forall_notMem
      intro n hn
      obtain ⟨⟨_, h1, hg, _⟩, _, _⟩ := hN n hn
      rw [h0, zero_mul, Int.gcd_zero_right] at hg
      simp at hg
      omega
    rw [hempty, card_empty, Nat.cast_zero]
    exact rate_nonneg X (by linarith)
  · obtain ⟨α, hα, hnu⟩ := exists_root_not_root_of_unity f hf hnc
    obtain ⟨K, hK, hmult⟩ := HB f hf α hα hnu
    exact grantham_rarity_of_orders f hf (localOrder α) K hK
      (fun p hp hp0 => orderWitness_localOrder f hf α hα p hp hp0) hmult

/-- **The same bound for Frobenius pseudoprimes** (Grantham 2001, §3). -/
theorem frobenius_pseudoprime_count_of_bound (HB : LocalOrderBound) (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, FrobeniusPseudoprime f n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate 2 X := by
  obtain ⟨X₀, hX₀, hall⟩ := grantham_count_of_bound HB f hf hnc
  exact ⟨X₀, hX₀, fun X hX N hN => hall X hX N (fun n hn =>
    ⟨passesFactorization_of_probablePrime f n (hN n hn).1.1, (hN n hn).1.2, (hN n hn).2⟩)⟩

/-- `rate 2 X ≤ X ^ (1 - log₃ X / (2 log₂ X))` once `log log log X ≥ 1`: Grantham's exponent. -/
theorem rate_two_le_grantham (X : ℝ) (hX : 1 < X) (hu : 1 ≤ Rankin.u X) (hv : 0 < Rankin.v X) :
    Rankin.rate 2 X ≤ X ^ (1 - Rankin.u X / (2 * Rankin.v X)) := by
  have hX0 : 0 < X := by linarith
  unfold Rankin.rate
  rw [Real.rpow_def_of_pos hX0]
  have hlog : Real.log X = Rankin.H X := rfl
  have e : Real.log X * (1 - Rankin.u X / (2 * Rankin.v X)) =
      Real.log X + -(Rankin.H X * (Rankin.u X / (2 * Rankin.v X))) := by rw [hlog]; ring
  rw [e, Real.exp_add, Real.exp_log hX0]
  apply mul_le_mul_of_nonneg_left _ hX0.le
  apply Real.exp_le_exp.mpr
  have hH : 0 < Rankin.H X := Real.log_pos hX
  have hlu : 0 ≤ Real.log (Rankin.u X) := Real.log_nonneg hu
  have h1 : Rankin.H X / (2 * Rankin.v X) * (Rankin.u X + Real.log (Rankin.u X) / 3) =
      Rankin.H X * (Rankin.u X / (2 * Rankin.v X)) + Rankin.H X / (2 * Rankin.v X) * (Real.log (Rankin.u X) / 3) := by
    ring
  have h2 : 0 ≤ Rankin.H X / (2 * Rankin.v X) * (Real.log (Rankin.u X) / 3) := by positivity
  linarith

end PerrinI.Grantham

end

#print axioms PerrinI.Grantham.grantham_count_of_bound
#print axioms PerrinI.Grantham.frobenius_pseudoprime_count_of_bound
#print axioms PerrinI.Grantham.rate_two_le_grantham
