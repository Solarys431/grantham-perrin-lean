module

public import PerrinGrantham.MasterRankin
public import PerrinGrantham.OmegaBound

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Real Finset

def masterConstant (h C : ℕ) : ℝ :=
  max 1 (2 * (h : ℝ) * Real.log C)

def masterWeight (h C : ℕ) (X : ℝ) : ℝ :=
  Real.exp (masterConstant h C * H X / v X)

theorem masterConstant_ge_one (h C : ℕ) :
    1 ≤ masterConstant h C :=
  le_max_left _ _

theorem masterWeight_ge_one
    (h C : ℕ) (X : ℝ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    1 ≤ masterWeight h C X := by
  obtain ⟨hH, hv, _⟩ := rankin_basic X hX hu
  have hc := masterConstant_ge_one h C
  have hc0 : 0 < masterConstant h C := by linarith
  have hH0 : 0 < H X := by linarith
  have hv0 : 0 < v X := by linarith
  unfold masterWeight
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem master_omega_uniform
    (h C D : ℕ) (X : ℝ)
    (hh : 2 ≤ h)
    (hC : 1 ≤ C)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h) :
    (C : ℝ) ^ D.primeFactors.card
      ≤ masterWeight h C X := by
  obtain ⟨hH, hv, huv⟩ := rankin_basic X hX hu
  have hX1 : 1 < X :=
    lt_trans (Real.one_lt_exp_iff.mpr
      (by norm_num : (0 : ℝ) < 1)) hX
  have hv6 : 6 ≤ v X := by
    nlinarith [mul_self_le_mul_self
      (by norm_num : (0 : ℝ) ≤ 64) hu]
  have hv0 : 0 < v X := by linarith
  have hH0 : 0 < H X := by linarith
  have hc :
      2 * (h : ℝ) * Real.log C
        ≤ masterConstant h C :=
    le_max_right _ _

  have hom := omega_pow_bound C h D X
    hC (by omega) hX1 hv6 hD hDX

  unfold masterWeight
  apply hom.trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hH0.le)
    hv0.le

theorem sqrt_H_le_H_div_v
    (X : ℝ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    Real.sqrt (H X) ≤ H X / v X := by
  obtain ⟨hH, hv, huv⟩ := rankin_basic X hX hu

  have hv64 : 64 ≤ v X := by
    nlinarith [mul_self_le_mul_self
      (by norm_num : (0 : ℝ) ≤ 64) hu]

  have hv0 : 0 < v X := by linarith
  have hH0 : 0 < H X := by linarith

  have he := exp_half_ge_sq (v X) hv64

  have he' :
      Real.exp (v X / 2) ≤ H X := by
    calc
      _ ≤ Real.exp (v X) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = H X := Real.exp_log hH0

  have hsq : v X ^ 2 ≤ H X := by
    rw [sq]
    exact he.trans he'

  have hs : v X ≤ Real.sqrt (H X) :=
    Real.le_sqrt_of_sq_le hsq

  rw [le_div_iff₀ hv0]
  calc
    _ ≤ Real.sqrt (H X) * Real.sqrt (H X) :=
      mul_le_mul_of_nonneg_left hs
        (Real.sqrt_nonneg _)
    _ = H X := Real.mul_self_sqrt hH0.le

theorem master_euler_uniform
    (h C : ℕ) (X : ℝ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    Real.exp (H X ^ (1 / 2 : ℝ))
      ≤ masterWeight h C X := by
  obtain ⟨hH, hv, _⟩ := rankin_basic X hX hu

  have hv0 : 0 < v X := by linarith
  have hH0 : 0 < H X := by linarith
  have hc := masterConstant_ge_one h C

  unfold masterWeight
  apply Real.exp_le_exp.mpr
  rw [← Real.sqrt_eq_rpow]

  calc
    _ ≤ H X / v X :=
      sqrt_H_le_H_div_v X hX hu
    _ ≤ (masterConstant h C * H X) / v X :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hH0.le hc)
        hv0.le

def masterLogMargin (h C : ℕ) (K : ℝ) : ℝ :=
  12 * (K + 6 + 4 * masterConstant h C +
    2 * (h : ℝ))

def masterThreshold (h C : ℕ) (K : ℝ) : ℝ :=
  Real.exp (Real.exp (Real.exp
    (max 64 (Real.exp (masterLogMargin h C K)))))

theorem masterThreshold_gt_one
    (h C : ℕ) (K : ℝ) :
    1 < masterThreshold h C K := by
  unfold masterThreshold
  exact Real.one_lt_exp_iff.mpr (Real.exp_pos _)

theorem masterThreshold_spec
    (h C : ℕ) (K X : ℝ)
    (hx : masterThreshold h C K ≤ X) :
    Real.exp 1 < X ∧
    64 ≤ u X ∧
    masterLogMargin h C K ≤ Real.log (u X) := by
  let L := masterLogMargin h C K
  let Y := max 64 (Real.exp L)

  have hY64 : 64 ≤ Y := le_max_left _ _
  have hYL : Real.exp L ≤ Y := le_max_right _ _

  have hx' :
      Real.exp (Real.exp (Real.exp Y)) ≤ X := hx

  have hx0 : 0 < X :=
    lt_of_lt_of_le (Real.exp_pos _) hx'

  have h1 : Real.exp (Real.exp Y) ≤ H X := by
    unfold H
    exact (Real.le_log_iff_exp_le hx0).mpr hx'

  have hH0 : 0 < H X :=
    lt_of_lt_of_le (Real.exp_pos _) h1

  have h2 : Real.exp Y ≤ v X := by
    unfold v
    exact (Real.le_log_iff_exp_le hH0).mpr h1

  have hv0 : 0 < v X :=
    lt_of_lt_of_le (Real.exp_pos _) h2

  have h3 : Y ≤ u X := by
    unfold u
    exact (Real.le_log_iff_exp_le hv0).mpr h2

  have hu : 64 ≤ u X := hY64.trans h3
  have hu0 : 0 < u X := by linarith

  have hX' : Real.exp 1 < X := by
    have he : 1 < Real.exp (Real.exp Y) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr he) hx'

  exact ⟨hX', hu,
    (Real.le_log_iff_exp_le hu0).mpr
      (hYL.trans h3)⟩

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.master_omega_uniform
#print axioms PerrinI.Rankin.master_euler_uniform
#print axioms PerrinI.Rankin.masterThreshold_spec

#print axioms PerrinI.Rankin.masterConstant_ge_one
#print axioms PerrinI.Rankin.masterWeight_ge_one
#print axioms PerrinI.Rankin.master_omega_uniform
#print axioms PerrinI.Rankin.sqrt_H_le_H_div_v
#print axioms PerrinI.Rankin.master_euler_uniform
#print axioms PerrinI.Rankin.masterThreshold_gt_one
#print axioms PerrinI.Rankin.masterThreshold_spec
