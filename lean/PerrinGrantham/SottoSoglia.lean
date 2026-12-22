module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Below the threshold: interval blocks and the harmonic sum

Primes `p` with `b ≤ p < (J + 1) b`, split by `j = p / b ∈ [1, J]`. If each block contains at most `R` of them, then
`∑ p^{-1+δ} ≤ R b^{-1+δ} J^δ (1 + log J)`.
-/

namespace PerrinI.Rankin

open Finset Real

theorem rpow_neg_le_of_le {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : e ≤ 0) : y ^ e ≤ x ^ e :=
  Real.rpow_le_rpow_of_nonpos hx hxy he

/-- `∑_{j=1}^{J} j^{-1+δ} ≤ J^δ (1 + log J)` for `0 ≤ δ`. -/
theorem sum_rpow_le (J : ℕ) (hJ : 1 ≤ J) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∑ j ∈ Icc 1 J, (j : ℝ) ^ (-1 + δ) ≤ (J : ℝ) ^ δ * (1 + Real.log J) := by
  have hterm : ∀ j ∈ Icc 1 J, (j : ℝ) ^ (-1 + δ) ≤ (J : ℝ) ^ δ * (1 / (j : ℝ)) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (mem_Icc.mp hj).2
    have hj0 : (0 : ℝ) < j := by linarith
    rw [Real.rpow_add hj0, Real.rpow_neg_one, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hj0.le hjJ hδ) (by positivity)
  calc ∑ j ∈ Icc 1 J, (j : ℝ) ^ (-1 + δ) ≤ ∑ j ∈ Icc 1 J, (J : ℝ) ^ δ * (1 / (j : ℝ)) := sum_le_sum hterm
    _ = (J : ℝ) ^ δ * ∑ j ∈ Icc 1 J, (1 / (j : ℝ)) := by rw [mul_sum]
    _ ≤ (J : ℝ) ^ δ * (1 + Real.log J) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := harmonic_le_one_add_log J
        have e : (harmonic J : ℝ) = ∑ j ∈ Icc 1 J, (1 / (j : ℝ)) := by
          rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
        rw [← e]; exact h

/-- **Below the threshold.** -/
theorem sum_below (s : Finset ℕ) (b J : ℕ) (hb : 0 < b) (hJ : 1 ≤ J) (R δ : ℝ) (hR : 0 ≤ R)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hs : ∀ p ∈ s, b ≤ p ∧ p < (J + 1) * b)
    (hblock : ∀ j, ((s.filter (fun p => p / b = j)).card : ℝ) ≤ R) :
    ∑ p ∈ s, (p : ℝ) ^ (-1 + δ) ≤ R * (b : ℝ) ^ (-1 + δ) * ((J : ℝ) ^ δ * (1 + Real.log J)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hmaps : ∀ p ∈ s, p / b ∈ Icc 1 J := by
    intro p hp
    obtain ⟨h1, h2⟩ := hs p hp
    rw [mem_Icc]
    constructor
    · exact (Nat.one_le_div_iff hb).mpr h1
    · have := Nat.div_lt_of_lt_mul (by rw [mul_comm] at h2; exact h2)
      omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ j ∈ Icc 1 J, ∑ p ∈ s.filter (fun p => p / b = j), (p : ℝ) ^ (-1 + δ)
      ≤ R * ((b : ℝ) ^ (-1 + δ) * (j : ℝ) ^ (-1 + δ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjb0 : (0 : ℝ) < (j : ℝ) * b := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      positivity
    have hterm : ∀ p ∈ s.filter (fun p => p / b = j), (p : ℝ) ^ (-1 + δ) ≤ ((j : ℝ) * b) ^ (-1 + δ) := by
      intro p hp
      rw [mem_filter] at hp
      have hle : j * b ≤ p := by rw [← hp.2]; exact Nat.div_mul_le_self p b
      have hle' : (j : ℝ) * b ≤ p := by exact_mod_cast hle
      exact rpow_neg_le_of_le hjb0 hle' (by linarith)
    calc ∑ p ∈ s.filter (fun p => p / b = j), (p : ℝ) ^ (-1 + δ)
        ≤ ∑ _p ∈ s.filter (fun p => p / b = j), ((j : ℝ) * b) ^ (-1 + δ) := sum_le_sum hterm
      _ = ((s.filter (fun p => p / b = j)).card : ℝ) * ((j : ℝ) * b) ^ (-1 + δ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ R * ((j : ℝ) * b) ^ (-1 + δ) :=
          mul_le_mul_of_nonneg_right (hblock j) (by positivity)
      _ = R * ((b : ℝ) ^ (-1 + δ) * (j : ℝ) ^ (-1 + δ)) := by
          rw [Real.mul_rpow (by positivity) hb0.le, mul_comm ((j : ℝ) ^ (-1 + δ))]
  calc ∑ j ∈ Icc 1 J, ∑ p ∈ s.filter (fun p => p / b = j), (p : ℝ) ^ (-1 + δ)
      ≤ ∑ j ∈ Icc 1 J, R * ((b : ℝ) ^ (-1 + δ) * (j : ℝ) ^ (-1 + δ)) := sum_le_sum hinner
    _ = R * (b : ℝ) ^ (-1 + δ) * ∑ j ∈ Icc 1 J, (j : ℝ) ^ (-1 + δ) := by
        rw [mul_assoc, ← mul_sum, ← mul_sum]
    _ ≤ R * (b : ℝ) ^ (-1 + δ) * ((J : ℝ) ^ δ * (1 + Real.log J)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_le J hJ δ hδ0) (by positivity)

end PerrinI.Rankin

#print axioms PerrinI.Rankin.sum_below
