module

public import PerrinGrantham.MasterAssembly
public import PerrinGrantham.MasterUniform
public import PerrinGrantham.MasterAbsorb

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

theorem master_target_proved : MasterTarget := by
  intro h C K a hh hC hK ha ha'

  have hEuler :=
    euler_target_proved h C K a hh hC hK ha ha'

  obtain ⟨XE, hXE, hEulerX⟩ :=
    hEuler (1 / 2) (by norm_num)

  let XA := masterThreshold h C K

  refine ⟨max XE XA,
    lt_of_lt_of_le hXE (le_max_left _ _), ?_⟩

  intro X hx s d hs hm hr N hN

  have hxE : XE ≤ X :=
    (le_max_left _ _).trans hx

  have hxA : masterThreshold h C K ≤ X :=
    (le_max_right XE XA).trans hx

  obtain ⟨hX, hu, hmargin⟩ :=
    masterThreshold_spec h C K X hxA

  have hX1 : 1 ≤ X :=
    hXE.le.trans hxE

  have hX0 : 0 < X := by linarith

  obtain ⟨_, hv, _⟩ := rankin_basic X hX hu

  have hv0 : 0 < v X := by linarith
  have hu0 : 0 < u X := by linarith
  have ha0 : 0 < a := by linarith

  have hlu : 0 ≤ Real.log (u X) :=
    Real.log_nonneg (by linarith)

  have hd0 : 0 ≤ delta a X := by
    unfold delta eta
    positivity

  have hd1 := delta_half a X ha hX hu

  let B := X ^ delta a X
  let W := masterWeight h C X

  have hB : 1 ≤ B :=
    Real.one_le_rpow hX1 hd0

  have hBX : B ≤ X := by
    calc
      _ ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          hX1 (by linarith)
      _ = X := Real.rpow_one X

  have hw1 : 1 ≤ W :=
    masterWeight_ge_one h C X hX hu

  have hw :
      ∀ D : ℕ, 0 < D → (D : ℝ) ≤ X ^ h →
        (C : ℝ) ^ D.primeFactors.card ≤ W := by
    intro D hD hDX
    exact master_omega_uniform h C D X
      hh hC hX hu hD hDX

  have he : EulerAt s d h C K a X W := by
    intro D hD hDX _hDs t ht hmt hrt
    exact (hEulerX X hxE D hD hDX t d
      ht hmt hrt).trans
        (master_euler_uniform h C X hX hu)

  have hrec :=
    master_recomposition N s d h C K a X B W
      hh hX1 hB hBX hK ha ha' hw1
      hd0 hd1 hN hs hm hr hw he

  have habs :=
    master_absorb h K a (masterConstant h C) X
      hK ha ha'
      (masterConstant_ge_one h C)
      hX hu hmargin

  exact hrec.trans habs

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.master_target_proved
