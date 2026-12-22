module

public import PerrinGrantham.RankinDefs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

def dyadicPrimes (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime

theorem dyadic_card_mul (j : ℕ) :
    ((dyadicPrimes j).card : ℝ) * (j : ℝ)
      ≤ 4 * (2 : ℝ) ^ j := by
  have hlog : 0 < Real.log 2 :=
    Real.log_pos (by norm_num)

  have hsub :
      dyadicPrimes j ⊆ Nat.primesLE (2 ^ (j + 1)) := by
    intro p hp
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr
      ⟨(Finset.mem_Ico.mp hpI).2.le, hpP⟩

  have hlow :
      ((dyadicPrimes j).card : ℝ) *
        ((j : ℝ) * Real.log 2)
      ≤ ∑ p ∈ dyadicPrimes j, Real.log (p : ℝ) := by
    calc
      _ = ∑ _p ∈ dyadicPrimes j,
          (j : ℝ) * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 ^ j ≤ p :=
            (Finset.mem_Ico.mp
              (Finset.mem_filter.mp hp).1).1
          have hc : (2 : ℝ) ^ j ≤ (p : ℝ) := by
            exact_mod_cast hp2
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hc

  have hsum :
      (∑ p ∈ dyadicPrimes j, Real.log (p : ℝ))
      ≤ Real.log 4 * (2 : ℝ) ^ (j + 1) := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (j + 1)),
            Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp _
          have hp1 :=
            (Nat.mem_primesLE.mp hp).2.one_lt
          exact Real.log_nonneg (by exact_mod_cast hp1.le)
      _ = Chebyshev.theta
            ((2 ^ (j + 1) : ℕ) : ℝ) :=
          (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ _ := by
          have ht := Chebyshev.theta_le_log4_mul_x
            (x := ((2 ^ (j + 1) : ℕ) : ℝ))
            (by positivity)
          have e : (((2 ^ (j + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (j + 1) := by push_cast; ring
          rw [e] at ht ⊢
          exact ht

  have h4 : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num

  have hh := hlow.trans hsum
  rw [h4, pow_succ] at hh
  apply (mul_le_mul_iff_left₀ hlog).mp
  nlinarith only [hh]

theorem dyadic_card_le (j : ℕ) (hj : 0 < j) :
    ((dyadicPrimes j).card : ℝ)
      ≤ 4 * (2 : ℝ) ^ j / (j : ℝ) := by
  exact (le_div_iff₀ (by positivity : 0 < (j : ℝ))).mpr
    (dyadic_card_mul j)

theorem dyadic_weight_le
    (j : ℕ) (hj : 0 < j)
    (t : ℝ) (ht : t ≤ 1) :
    (∑ p ∈ dyadicPrimes j,
      (p : ℝ) ^ (-1 + t))
    ≤ 4 * Real.exp ((j : ℝ) * Real.log 2 * t)
        / (j : ℝ) := by
  have hjR : 0 < (j : ℝ) := by positivity
  have hpow : 0 < (2 : ℝ) ^ j := by positivity

  calc
    _ ≤ ∑ _p ∈ dyadicPrimes j,
          ((2 : ℝ) ^ j) ^ (-1 + t) := by
        apply Finset.sum_le_sum
        intro p hp
        have hle : (2 : ℝ) ^ j ≤ (p : ℝ) := by
          exact_mod_cast
            (Finset.mem_Ico.mp
              (Finset.mem_filter.mp hp).1).1
        exact Real.rpow_le_rpow_of_nonpos
          hpow hle (by linarith)
    _ = ((dyadicPrimes j).card : ℝ) *
          (((2 : ℝ) ^ j) ^ (-1 + t)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (2 : ℝ) ^ j / (j : ℝ)) *
          (((2 : ℝ) ^ j) ^ (-1 + t)) :=
        mul_le_mul_of_nonneg_right
          (dyadic_card_le j hj) (by positivity)
    _ = _ := by
        rw [Real.rpow_add hpow,
            Real.rpow_neg_one,
            Real.rpow_def_of_pos hpow,
            Real.log_pow]
        field_simp

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.dyadic_card_mul
#print axioms PerrinI.Rankin.dyadic_card_le
#print axioms PerrinI.Rankin.dyadic_weight_le
