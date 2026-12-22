module

public import PerrinGrantham.PrimeWeight

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real
open scoped Pointwise

/-- Weight of a divisor. -/
def divWeight (C : ℕ) (t : ℝ) (b : ℕ) : ℝ :=
  (C : ℝ) ^ b.primeFactors.card *
    (b : ℝ) ^ (-1 + t)

def divWeightSum (C : ℕ) (t : ℝ) (D : ℕ) : ℝ :=
  ∑ b ∈ D.divisors, divWeight C t b

theorem divWeight_nonneg (C : ℕ) (t : ℝ) (b : ℕ) :
    0 ≤ divWeight C t b := by
  unfold divWeight
  positivity

theorem divWeightSum_nonneg (C : ℕ) (t : ℝ) (D : ℕ) :
    0 ≤ divWeightSum C t D := by
  exact Finset.sum_nonneg
    (fun b _ => divWeight_nonneg C t b)

@[simp]
theorem divWeight_one (C : ℕ) (t : ℝ) :
    divWeight C t 1 = 1 := by
  simp [divWeight]

/-- Multiplicativity on coprime arguments. -/
theorem divWeight_mul (C : ℕ) (t : ℝ)
    {m n : ℕ} (hmn : m.Coprime n) :
    divWeight C t (m * n) =
      divWeight C t m * divWeight C t n := by
  unfold divWeight
  rw [hmn.primeFactors_mul,
      Finset.card_union_of_disjoint
        hmn.disjoint_primeFactors,
      pow_add, Nat.cast_mul,
      Real.mul_rpow (by positivity : 0 ≤ (m : ℝ))
        (by positivity : 0 ≤ (n : ℝ))]
  ring

/-- The divisor sum is multiplicative. -/
theorem divWeightSum_mul (C : ℕ) (t : ℝ)
    {m n : ℕ} (hmn : m.Coprime n) :
    divWeightSum C t (m * n) =
      divWeightSum C t m * divWeightSum C t n := by
  unfold divWeightSum
  rw [Nat.divisors_mul, Finset.mul_def,
      Finset.sum_image hmn.mul_injOn_divisors,
      Finset.sum_product, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hc : i.Coprime j :=
    (hmn.coprime_dvd_left
      (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hj)
  exact divWeight_mul C t hc

theorem prime_weight_small
    {p : ℕ} (hp : p.Prime)
    {t : ℝ} (ht : t ≤ 1 / 2) :
    0 < (p : ℝ) ^ (-1 + t) ∧
      (p : ℝ) ^ (-1 + t) ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hz : 0 < (p : ℝ) ^ (-1 + t) :=
    Real.rpow_pos_of_pos hp0 _
  refine ⟨hz, ?_⟩
  have hs :
      (p : ℝ) ^ (-1 + t) *
        (p : ℝ) ^ (-1 + t) ≤ 1 / 2 := by
    rw [← Real.rpow_add hp0]
    calc
      _ ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith) (by linarith)
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hp0
          (by norm_num : (0 : ℝ) < 2)]
        simpa using hp2
  by_contra! h
  have hpos := mul_pos
    (sub_pos.mpr h)
    (show 0 < (p : ℝ) ^ (-1 + t) + 3 / 4
      by linarith)
  nlinarith

theorem finite_geom_le_four
    (z : ℝ) (hz : 0 ≤ z)
    (hz' : z ≤ 3 / 4) (k : ℕ) :
    (∑ i ∈ Finset.range k, z ^ i) ≤ 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp only [pow_succ, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right ih hz]

theorem divWeight_prime_pow_succ
    (C : ℕ) (t : ℝ)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    divWeight C t (p ^ (i + 1)) =
      (C : ℝ) *
        ((p : ℝ) ^ (-1 + t)) ^ (i + 1) := by
  unfold divWeight
  rw [Nat.primeFactors_prime_pow
        (Nat.succ_ne_zero i) hp,
      Finset.card_singleton, pow_one, Nat.cast_pow]
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  rw [← Real.rpow_natCast_mul hp0,
      ← Real.rpow_mul_natCast hp0]
  congr 2
  ring

theorem divWeightSum_prime_pow
    (C : ℕ) (t : ℝ) (ht : t ≤ 1 / 2)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divWeightSum C t (p ^ k)
      ≤ Real.exp
        (4 * (C : ℝ) * (p : ℝ) ^ (-1 + t)) := by
  let z : ℝ := (p : ℝ) ^ (-1 + t)
  obtain ⟨hz0, hz⟩ := prime_weight_small hp ht
  have hg := finite_geom_le_four z hz0.le hz k
  have hC : 0 ≤ (C : ℝ) := by positivity
  have hw : ∀ i : ℕ,
      divWeight C t (p ^ (i + 1)) =
        (C : ℝ) * z ^ (i + 1) :=
    divWeight_prime_pow_succ C t hp
  unfold divWeightSum
  rw [Nat.sum_divisors_prime_pow hp]
  calc
    _ = (C : ℝ) *
          ((∑ i ∈ Finset.range k, z ^ i) * z)
          + 1 := by
        rw [Finset.sum_range_succ', pow_zero,
            divWeight_one]
        simp_rw [hw]
        simp_rw [pow_succ]
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (C : ℝ) * (4 * z) + 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hg hz0.le)
            hC)
          le_rfl
    _ = 4 * (C : ℝ) * z + 1 := by ring
    _ ≤ _ := Real.add_one_le_exp _

theorem divisor_euler
    (C : ℕ) (t : ℝ) (ht : t ≤ 1 / 2)
    (D : ℕ) :
    divWeightSum C t D ≤
      Real.exp (4 * (C : ℝ) *
        ∑ p ∈ D.primeFactors,
          (p : ℝ) ^ (-1 + t)) := by
  induction D using Nat.recOnPosPrimePosCoprime with
  | zero =>
    simp [divWeightSum]
  | one =>
    simp [divWeightSum]
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp,
        Finset.sum_singleton]
    exact divWeightSum_prime_pow C t ht hp k
  | coprime a b ha hb hab iha ihb =>
    rw [divWeightSum_mul C t hab,
        hab.primeFactors_mul,
        Finset.sum_union hab.disjoint_primeFactors,
        mul_add, Real.exp_add]
    exact mul_le_mul iha ihb
      (divWeightSum_nonneg C t b)
      (Real.exp_pos _).le

theorem tau_le_half
    (X : ℝ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    tau X ≤ 1 / 2 := by
  have hX0 : 0 < X := lt_trans (Real.exp_pos _) hX
  have hH : 1 < H X := by
    unfold H
    exact (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hv : 0 < v X := Real.log_pos hH
  have hu0 : 0 < u X := by linarith
  have hev : Real.exp (u X) = v X :=
    Real.exp_log hv
  have hlogu : Real.log (u X) ≤ u X - 1 :=
    Real.log_le_sub_one_of_pos hu0
  have hvbig : u X * u X ≤ v X := by
    have he := exp_half_ge_sq (u X) hu
    have he' :
        Real.exp (u X / 2) ≤ Real.exp (u X) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hev] at he'
    exact he.trans he'
  have heq : tau X =
      (u X + Real.log (u X) / 2 + 1) / v X := by
    unfold tau eta
    ring
  rw [heq, div_le_iff₀ hv]
  nlinarith [mul_nonneg hu0.le (sub_nonneg.mpr hu)]

theorem divisor_euler_bound
    (X : ℝ) (h C D : ℕ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h) :
    (∑ b ∈ D.divisors,
      (C : ℝ) ^ b.primeFactors.card *
        (b : ℝ) ^ (-1 + tau X))
    ≤ Real.exp
        (4 * (C : ℝ) * (72 + 3 * (h : ℝ)) *
          v X / Real.sqrt (u X)) := by
  have ht := tau_le_half X hX hu
  have hp := prime_weight_bound X h D hX hu hD hDX
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ 4 * (C : ℝ) by positivity)
  change divWeightSum C (tau X) D ≤ _
  calc
    _ ≤ _ := divisor_euler C (tau X) ht D
    _ ≤ Real.exp
          (4 * (C : ℝ) *
            ((72 + 3 * (h : ℝ)) *
              v X / Real.sqrt (u X))) :=
        Real.exp_le_exp.mpr hm
    _ = _ := by
        congr 1
        ring

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.divWeightSum_mul
#print axioms PerrinI.Rankin.divWeightSum_prime_pow
#print axioms PerrinI.Rankin.divisor_euler
#print axioms PerrinI.Rankin.tau_le_half
#print axioms PerrinI.Rankin.divisor_euler_bound

#print axioms PerrinI.Rankin.divisor_euler
#print axioms PerrinI.Rankin.divisor_euler_bound
