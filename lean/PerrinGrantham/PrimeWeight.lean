module

public import PerrinGrantham.Dyadic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

theorem exp_split_bound
    (T z : ℝ) (hT : 0 < T) (hz : 0 ≤ z) :
    Real.exp z ≤ Real.exp (T / 2)
      + (2 * z / T) * Real.exp z := by
  rcases le_total z (T / 2) with h | h
  · exact le_add_of_le_of_nonneg
      (Real.exp_le_exp.mpr h) (by positivity)
  · have hc : 1 ≤ 2 * z / T := by
      rw [le_div_iff₀ hT]
      linarith
    have hm := mul_le_mul_of_nonneg_right
      hc (Real.exp_pos z).le
    nlinarith [Real.exp_pos (T / 2)]

theorem exp_telescope_step (t : ℝ) (j : ℕ) :
    t * Real.exp ((j : ℝ) * t)
      ≤ Real.exp (((j + 1 : ℕ) : ℝ) * t)
        - Real.exp ((j : ℝ) * t) := by
  have he := Real.add_one_le_exp t
  have hm := mul_le_mul_of_nonneg_right
    he (Real.exp_pos ((j : ℝ) * t)).le
  push_cast
  rw [add_mul, one_mul, Real.exp_add]
  nlinarith only [hm]

theorem exp_telescope (t : ℝ) (J : ℕ)
    (hJ : 1 ≤ J) :
    (∑ j ∈ Finset.Icc 1 J,
      t * Real.exp ((j : ℝ) * t))
    ≤ Real.exp (((J + 1 : ℕ) : ℝ) * t) := by
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J,
          (Real.exp (((j + 1 : ℕ) : ℝ) * t)
            - Real.exp ((j : ℝ) * t)) :=
        Finset.sum_le_sum
          (fun j _ => exp_telescope_step t j)
    _ = Real.exp (((J + 1 : ℕ) : ℝ) * t)
          - Real.exp ((1 : ℕ) * t) := by
        exact Finset.sum_Icc_sub hJ
          (fun j : ℕ => Real.exp ((j : ℝ) * t))
    _ ≤ _ := sub_le_self _ (Real.exp_pos _).le

theorem harmonic_real_le (J : ℕ) :
    (∑ j ∈ Finset.Icc 1 J, (j : ℝ)⁻¹)
      ≤ 1 + Real.log J := by
  have h := harmonic_le_one_add_log J
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum,
    Rat.cast_inv, Rat.cast_natCast] using h

theorem weighted_exp_step
    (T t : ℝ) (j : ℕ)
    (hT : 0 < T) (ht : 0 ≤ t) (hj : 0 < j) :
    4 * Real.exp ((j : ℝ) * t) / (j : ℝ)
    ≤ 4 * Real.exp (T / 2) * (j : ℝ)⁻¹
      + (8 / T) * (t * Real.exp ((j : ℝ) * t)) := by
  have hjR : 0 < (j : ℝ) := by positivity
  have hs := exp_split_bound T ((j : ℝ) * t)
    hT (by positivity)
  have hm := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 4 / (j : ℝ))
  calc
    _ = (4 / (j : ℝ)) *
          Real.exp ((j : ℝ) * t) := by ring
    _ ≤ _ := hm
    _ = _ := by
        field_simp
        <;> ring

theorem weighted_exp_sum
    (T t : ℝ) (J : ℕ)
    (hT : 0 < T) (ht : 0 ≤ t)
    (hJ : 1 ≤ J) :
    (∑ j ∈ Finset.Icc 1 J,
       4 * Real.exp ((j : ℝ) * t) / (j : ℝ))
    ≤ 4 * Real.exp (T / 2) * (1 + Real.log J)
      + (8 / T) *
        Real.exp (((J + 1 : ℕ) : ℝ) * t) := by
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 J,
        (4 * Real.exp (T / 2) * (j : ℝ)⁻¹
        + (8 / T) *
          (t * Real.exp ((j : ℝ) * t))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact weighted_exp_step T t j hT ht
          (Finset.mem_Icc.mp hj).1
    _ = 4 * Real.exp (T / 2) *
          (∑ j ∈ Finset.Icc 1 J, (j : ℝ)⁻¹)
        + (8 / T) *
          (∑ j ∈ Finset.Icc 1 J,
            t * Real.exp ((j : ℝ) * t)) := by
        rw [Finset.sum_add_distrib,
            Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left
          (harmonic_real_le J) (by positivity))
        (mul_le_mul_of_nonneg_left
          (exp_telescope t J hJ) (by positivity))

end PerrinI.Rankin

namespace PerrinI.Rankin

open Finset Real

theorem exp_half_ge_sq (T : ℝ) (hT : 64 ≤ T) :
    T * T ≤ Real.exp (T / 2) := by
  have ht : 0 < T := by linarith
  have h8 : T / 8 ≤ Real.exp (T / 8) := by
    linarith [Real.add_one_le_exp (T / 8)]
  have h4 : T ≤ Real.exp (T / 4) := by
    rw [show T / 4 = T / 8 + T / 8 by ring,
        Real.exp_add]
    calc
      T ≤ T / 8 * (T / 8) := by
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hT)]
      _ ≤ _ := mul_le_mul h8 h8
        (by positivity) (Real.exp_pos _).le
  rw [show T / 2 = T / 4 + T / 4 by ring,
      Real.exp_add]
  exact mul_le_mul h4 h4 ht.le (Real.exp_pos _).le

theorem first_exp_term (T J : ℝ)
    (hT : 64 ≤ T)
    (hJ : 1 + Real.log J ≤ 2 * T) :
    4 * Real.exp (T / 2) * (1 + Real.log J)
      ≤ 8 * Real.exp T / T := by
  have ht : 0 < T := by linarith
  have h2 := exp_half_ge_sq T hT
  rw [le_div_iff₀ ht]
  calc
    _ ≤ 4 * Real.exp (T / 2) * (2 * T) * T :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ
          (by positivity)) ht.le
    _ = 8 * Real.exp (T / 2) * (T * T) := by ring
    _ ≤ 8 * Real.exp (T / 2) *
          Real.exp (T / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * Real.exp T := by
      rw [mul_assoc, ← Real.exp_add,
          show T / 2 + T / 2 = T by ring]

theorem weighted_exp_final
    (T t : ℝ) (J : ℕ)
    (hT : 64 ≤ T)
    (ht : 0 ≤ t)
    (hJ : 1 ≤ J)
    (hlog : 1 + Real.log J ≤ 2 * T)
    (hend : ((J + 1 : ℕ) : ℝ) * t
      ≤ T + Real.log 2) :
    (∑ j ∈ Finset.Icc 1 J,
      4 * Real.exp ((j : ℝ) * t) / (j : ℝ))
      ≤ 24 * Real.exp T / T := by
  have hT0 : 0 < T := by linarith
  have he :
      Real.exp (((J + 1 : ℕ) : ℝ) * t)
        ≤ Real.exp T * 2 := by
    calc
      _ ≤ Real.exp (T + Real.log 2) :=
        Real.exp_le_exp.mpr hend
      _ = _ := by
        rw [Real.exp_add,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ _ := weighted_exp_sum T t J hT0 ht hJ
    _ ≤ 8 * Real.exp T / T
          + (8 / T) * (Real.exp T * 2) :=
      add_le_add (first_exp_term T J hT hlog)
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by ring

theorem sum_small_dyadic
    (s : Finset ℕ) (J : ℕ) (t : ℝ)
    (ht : t ≤ 1)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.log 2 p ≤ J) :
    (∑ p ∈ s, (p : ℝ) ^ (-1 + t))
      ≤ ∑ j ∈ Finset.Icc 1 J,
          4 * Real.exp ((j : ℝ) * (Real.log 2 * t))
            / (j : ℝ) := by
  classical
  have hm : ∀ p ∈ s, Nat.log 2 p ∈ Finset.Icc 1 J := by
    intro p hp
    obtain ⟨hpr, hle⟩ := hs p hp
    refine Finset.mem_Icc.mpr ⟨?_, hle⟩
    exact Nat.le_log_of_pow_le (by norm_num)
      (by simpa using hpr.two_le)
  rw [← Finset.sum_fiberwise_of_maps_to hm
    (fun p : ℕ => (p : ℝ) ^ (-1 + t))]
  apply Finset.sum_le_sum
  intro j hj
  have hj1 : 0 < j := (Finset.mem_Icc.mp hj).1
  have hsub :
      (s.filter (fun p => Nat.log 2 p = j))
        ⊆ dyadicPrimes j := by
    intro p hp
    obtain ⟨hps, heq⟩ := Finset.mem_filter.mp hp
    have hpr := (hs p hps).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hpr⟩
    · rw [← heq]
      exact Nat.pow_log_le_self 2 hpr.ne_zero
    · rw [← heq]
      exact Nat.lt_pow_succ_log_self (by norm_num) p
  calc
    _ ≤ ∑ p ∈ dyadicPrimes j,
          (p : ℝ) ^ (-1 + t) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => by positivity)
    _ ≤ _ := by
      simpa only [mul_assoc] using
        dyadic_weight_le j hj1 t ht

theorem prime_log_sum_le
    (D : ℕ) (hD : 0 < D)
    (s : Finset ℕ)
    (hs : s ⊆ D.primeFactors) :
    (∑ p ∈ s, Real.log (p : ℝ))
      ≤ Real.log (D : ℝ) := by
  have hp : ∀ p ∈ D.primeFactors,
      1 ≤ (p : ℝ) := by
    intro p h
    exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_le
  calc
    _ ≤ ∑ p ∈ D.primeFactors, Real.log (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun p h _ => Real.log_nonneg (hp p h))
    _ = Real.log (∏ p ∈ D.primeFactors, (p : ℝ)) := by
      symm
      exact Real.log_prod (fun p h =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one (hp p h)))
    _ ≤ _ := by
      have hprod :
          (∏ p ∈ D.primeFactors, p) ≤ D :=
        Nat.le_of_dvd hD (Nat.prod_primeFactors_dvd D)
      apply Real.log_le_log
      · exact Finset.prod_pos
          (fun p h => lt_of_lt_of_le zero_lt_one (hp p h))
      · have := (Nat.cast_le (α := ℝ)).mpr hprod
        rw [Nat.cast_prod] at this
        exact this

theorem prime_weight_tail
    (D : ℕ) (hD : 0 < D)
    (s : Finset ℕ) (Y t L : ℝ)
    (hY : 1 < Y)
    (ht : t ≤ 1)
    (hs : s ⊆ D.primeFactors)
    (hlarge : ∀ p ∈ s, Y ≤ (p : ℝ))
    (hlog : Real.log (D : ℝ) ≤ L * Y) :
    (∑ p ∈ s, (p : ℝ) ^ (-1 + t))
      ≤ L * Real.exp (Real.log Y * t) /
          Real.log Y := by
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hl := Real.log_pos hY
  apply (le_div_iff₀ hl).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ p ∈ s,
          Y ^ (-1 + t) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul
          (Real.rpow_le_rpow_of_nonpos
            hY0 (hlarge p hp) (by linarith))
          (Real.log_le_log hY0 (hlarge p hp))
          hl.le (by positivity)
    _ ≤ Y ^ (-1 + t) * (L * Y) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((prime_log_sum_le D hD s hs).trans hlog)
          (by positivity)
    _ = _ := by
        rw [Real.rpow_add hY0, Real.rpow_neg_one,
            Real.rpow_def_of_pos hY0]
        field_simp

theorem prime_weight_bound
    (X : ℝ) (h D : ℕ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h) :
    (∑ p ∈ D.primeFactors,
      (p : ℝ) ^ (-1 + tau X))
    ≤ (72 + 3 * (h : ℝ)) *
        v X / Real.sqrt (u X) := by
  classical
  let T := u X + Real.log (u X) / 2 + 1
  let J := Nat.log 2 ⌊H X⌋₊
  let S : Finset ℕ := D.primeFactors.filter
    (fun p : ℕ => (p : ℝ) ≤ H X)
  let R : Finset ℕ := D.primeFactors.filter
    (fun p : ℕ => ¬ (p : ℝ) ≤ H X)

  have hX0 : 0 < X := lt_trans (Real.exp_pos _) hX
  have hH : 1 < H X := by
    unfold H
    exact (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hH0 : 0 < H X := by linarith
  have hv : 0 < v X := Real.log_pos hH
  have hu0 : 0 < u X := by linarith
  have hsu : 0 < Real.sqrt (u X) :=
    Real.sqrt_pos.2 hu0
  have hev : Real.exp (u X) = v X :=
    Real.exp_log hv
  have hlogu : 0 ≤ Real.log (u X) :=
    Real.log_nonneg (by linarith)
  have hlogu' : Real.log (u X) ≤ u X - 1 :=
    Real.log_le_sub_one_of_pos hu0
  have huT : u X ≤ T := by
    dsimp [T]
    linarith
  have hT : 64 ≤ T := hu.trans huT
  have hT0 : 0 < T := by linarith

  have hvbig : u X * u X ≤ v X := by
    have he := exp_half_ge_sq (u X) hu
    have he' : Real.exp (u X / 2) ≤ Real.exp (u X) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hev] at he'
    exact he.trans he'

  have huv : u X ≤ v X := by
    nlinarith [sq_nonneg (u X - 1)]
  have hTv : T ≤ v X := by
    dsimp [T]
    nlinarith [sq_nonneg (u X - 1)]

  have htau : tau X = T / v X := by
    unfold tau eta
    dsimp [T]
    ring
  have htau0 : 0 ≤ tau X := by
    rw [htau]
    positivity
  have htau1 : tau X ≤ 1 := by
    rw [htau]
    exact (div_le_iff₀ hv).mpr (by simpa using hTv)
  have htauT : v X * tau X = T := by
    rw [htau]
    field_simp

  have hExpT :
      Real.exp T ≤ 3 * v X * Real.sqrt (u X) := by
    have hs :
        Real.exp (Real.log (u X) / 2)
          = Real.sqrt (u X) := by
      rw [← Real.log_sqrt hu0.le, Real.exp_log hsu]
    dsimp [T]
    rw [Real.exp_add, Real.exp_add, hev, hs]
    nlinarith [mul_le_mul_of_nonneg_left
      Real.exp_one_lt_three.le
      (show 0 ≤ v X * Real.sqrt (u X) by positivity)]

  have hH2 : 2 ≤ H X := by
    have h2 : Real.log 2 ≤ Real.log (H X) := by
      change Real.log 2 ≤ v X
      linarith [Real.log_two_lt_d9]
    exact (Real.log_le_log_iff
      (by norm_num : (0 : ℝ) < 2) hH0).mp h2
  have hf2 : 2 ≤ ⌊H X⌋₊ :=
    Nat.le_floor (by exact_mod_cast hH2)
  have hJ : 1 ≤ J :=
    Nat.le_log_of_pow_le (by norm_num)
      (by simpa using hf2)

  have hJv : (J : ℝ) * Real.log 2 ≤ v X := by
    have hp : (2 : ℝ) ^ J ≤ H X := by
      calc
        _ ≤ (⌊H X⌋₊ : ℝ) := by
          exact_mod_cast
            (Nat.pow_log_le_self 2
              (by omega : ⌊H X⌋₊ ≠ 0))
        _ ≤ _ := Nat.floor_le hH0.le
    exact Real.le_log_of_pow_le (by norm_num) hp

  have hJ0 : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hJ2 : (J : ℝ) ≤ 2 * v X := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ Real.log 2 by
        linarith [Real.log_two_gt_d9]) hJ0.le]
  have hlogJ : 1 + Real.log J ≤ 2 * T := by
    have hl := Real.log_le_log hJ0 hJ2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      hv.ne'] at hl
    have he : Real.log (v X) = u X := rfl
    rw [he] at hl
    linarith [Real.log_two_lt_d9]

  have hend :
      ((J + 1 : ℕ) : ℝ) * (Real.log 2 * tau X)
        ≤ T + Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hJv htau0
    rw [htauT] at h1
    have h2 := mul_le_mul_of_nonneg_left htau1
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    push_cast
    nlinarith only [h1, h2]

  have hsmall :
      (∑ p ∈ S, (p : ℝ) ^ (-1 + tau X))
        ≤ 72 * v X / Real.sqrt (u X) := by
    have hs : ∀ p ∈ S, p.Prime ∧ Nat.log 2 p ≤ J := by
      intro p hp
      obtain ⟨hpD, hpH⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primeFactors.mp hpD).1,
        Nat.log_mono_right (Nat.le_floor hpH)⟩
    calc
      _ ≤ _ := sum_small_dyadic S J (tau X) htau1 hs
      _ ≤ 24 * Real.exp T / T :=
        weighted_exp_final T (Real.log 2 * tau X) J hT
          (mul_nonneg
            (Real.log_pos (by norm_num :
              (1 : ℝ) < 2)).le htau0)
          hJ hlogJ hend
      _ ≤ 24 * (3 * v X * Real.sqrt (u X)) / T :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExpT (by norm_num))
          hT0.le
      _ ≤ 24 * (3 * v X * Real.sqrt (u X)) / u X :=
        div_le_div_of_nonneg_left
          (by positivity) hu0 huT
      _ = _ := by
        have sq := Real.sq_sqrt hu0.le
        field_simp
        <;> nlinarith [congrArg
          (fun z : ℝ => 72 * v X * z) sq]

  have hlarge :
      (∑ p ∈ R, (p : ℝ) ^ (-1 + tau X))
        ≤ 3 * (h : ℝ) * v X / Real.sqrt (u X) := by
    have hs : R ⊆ D.primeFactors :=
      Finset.filter_subset _ _
    have hl : ∀ p ∈ R, H X ≤ (p : ℝ) := by
      intro p hp
      exact (lt_of_not_ge
        (Finset.mem_filter.mp hp).2).le
    have hlogD : Real.log (D : ℝ) ≤ (h : ℝ) * H X := by
      have hDD : 0 < (D : ℝ) := by exact_mod_cast hD
      have ht := Real.log_le_log hDD hDX
      rw [Real.log_pow] at ht
      exact ht
    calc
      _ ≤ _ := prime_weight_tail D hD R (H X)
        (tau X) (h : ℝ) hH htau1 hs hl hlogD
      _ = (h : ℝ) * Real.exp T / v X := by
        change (h : ℝ) * Real.exp (v X * tau X)
          / v X = _
        rw [htauT]
      _ ≤ (h : ℝ) *
            (3 * v X * Real.sqrt (u X)) / v X :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hExpT
            (by positivity)) hv.le
      _ = 3 * (h : ℝ) * Real.sqrt (u X) := by
        field_simp
      _ ≤ _ := by
        rw [le_div_iff₀ hsu]
        calc
          _ = 3 * (h : ℝ) * u X := by
            rw [mul_assoc, ← sq, Real.sq_sqrt hu0.le]
          _ ≤ _ := mul_le_mul_of_nonneg_left huv
            (by positivity)

  calc
    _ = (∑ p ∈ S, (p : ℝ) ^ (-1 + tau X))
        + (∑ p ∈ R, (p : ℝ) ^ (-1 + tau X)) := by
      exact (Finset.sum_filter_add_sum_filter_not
        D.primeFactors (fun p => (p : ℝ) ≤ H X)
        (fun p => (p : ℝ) ^ (-1 + tau X))).symm
    _ ≤ _ := add_le_add hsmall hlarge
    _ = _ := by ring

end PerrinI.Rankin

#print axioms PerrinI.Rankin.prime_weight_bound

end

#print axioms PerrinI.Rankin.prime_weight_bound
