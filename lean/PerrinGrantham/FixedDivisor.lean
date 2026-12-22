module

public import PerrinGrantham.SottoSoglia
public import PerrinGrantham.Divisore
public import PerrinGrantham.EulerBound

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

/-- Conversion from divisibility to the literal remainder condition. -/
theorem root_mod_of_dvd
    {p h m : ℕ} (hp : 0 < p)
    (hd : m ∣ p ^ h - 1) :
    p ^ h % m = 1 % m := by
  have hp1 : 1 ≤ p ^ h :=
    Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ hp.ne')
  exact ((Nat.modEq_iff_dvd' hp1).mpr hd).symm

/-- The extra prime need not be coprime to b. -/
theorem jump_omega
    {b ℓ : ℕ} (hb : 0 < b) (hl : ℓ.Prime) :
    (b * ℓ).primeFactors.card ≤
      b.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul hb.ne' hl.ne_zero,
      hl.primeFactors]
  exact (Finset.card_union_le _ _).trans
    (by simp)

theorem jump_count_filtered
    (s : Finset ℕ) (D h C b : ℕ)
    (d g : ℕ → ℕ)
    (hD : 0 < D) (hb : 0 < b)
    (hC : 1 ≤ C)
    (hs : ∀ p ∈ s, p.Prime ∧
      0 < d p ∧ d p ∣ D ∧ d p ∣ p ^ h - 1)
    (hgd : ∀ p ∈ s, g p ∣ d p)
    (hmax : ∀ p ∈ s, ∀ e,
      e ∣ d p → e ≤ p → e ≤ g p)
    (hr : rootBlockBound D h C) :
    ((s.filter (fun p => g p = b ∧ b < d p)).card : ℝ)
      ≤ (D.primeFactors.card : ℝ) *
          (C : ℝ) ^ (b.primeFactors.card + 1) := by
  classical
  let L : Finset ℕ :=
    D.primeFactors.filter (fun ℓ => b * ℓ ∣ D)
  let B : ℕ → Finset ℕ := fun ℓ =>
    (Finset.Ico 0 (0 + b * ℓ)).filter
      (fun x => x ^ h % (b * ℓ) = 1 % (b * ℓ))

  have hcover :
      s.filter (fun p => g p = b ∧ b < d p)
        ⊆ L.biUnion B := by
    intro p hp
    obtain ⟨hpS, hgb, hlt⟩ :=
      Finset.mem_filter.mp hp
    obtain ⟨hpr, hd0, hdD, hpow⟩ := hs p hpS
    have hbd : b ∣ d p := by
      rw [← hgb]
      exact hgd p hpS
    have hm : ∀ e, e ∣ d p → e ≤ p → e ≤ b := by
      intro e he hep
      rw [← hgb]
      exact hmax p hpS e he hep

    obtain ⟨ℓ, hℓ, hdiv, hjump⟩ :=
      PerrinI.exists_prime_jump
        (d p) p b hd0 hbd hm hlt

    have hbℓD : b * ℓ ∣ D :=
      dvd_trans hdiv hdD
    have hℓD : ℓ ∣ D :=
      dvd_trans (dvd_mul_left ℓ b) hbℓD

    refine Finset.mem_biUnion.mpr ⟨ℓ, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr
          ⟨hℓ, hℓD, hD.ne'⟩, hbℓD⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr
          ⟨Nat.zero_le _, by simpa using hjump⟩,
          root_mod_of_dvd hpr.pos
            (dvd_trans hdiv hpow)⟩

  have hblock : ∀ ℓ ∈ L,
      ((B ℓ).card : ℝ) ≤
        (C : ℝ) ^ (b.primeFactors.card + 1) := by
    intro ℓ hℓ
    obtain ⟨hmem, hm⟩ := Finset.mem_filter.mp hℓ
    have hp := (Nat.mem_primeFactors.mp hmem).1
    have hc : (1 : ℝ) ≤ C := by exact_mod_cast hC
    exact (hr (b * ℓ) 0
      (Nat.mul_pos hb hp.pos) hm).trans
        (by
          exact_mod_cast Nat.pow_le_pow_right hC
            (jump_omega hb hp))

  have hcard := (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le)

  calc
    _ ≤ ((∑ ℓ ∈ L, (B ℓ).card : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = ∑ ℓ ∈ L, ((B ℓ).card : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ _ℓ ∈ L,
          (C : ℝ) ^ (b.primeFactors.card + 1) :=
        Finset.sum_le_sum hblock
    _ = (L.card : ℝ) *
          (C : ℝ) ^ (b.primeFactors.card + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast
          (Finset.card_filter_le D.primeFactors
            (fun ℓ => b * ℓ ∣ D))

theorem omega_bound_rankin
    (X : ℝ) (D h : ℕ)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h) :
    (D.primeFactors.card : ℝ)
      ≤ 2 * (h : ℝ) * H X := by
  have h1 :
      (D.primeFactors.card : ℝ) * (1 / 2)
        ≤ ∑ p ∈ D.primeFactors,
            Real.log (p : ℝ) := by
    calc
      _ = ∑ _p ∈ D.primeFactors, (1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by
          exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        have hl := Real.log_le_log
          (by norm_num : (0 : ℝ) < 2) hp2
        linarith [Real.log_two_gt_d9]

  have h2 := prime_log_sum_le D hD
    D.primeFactors (by exact Finset.Subset.refl _)
  have h3 := Real.log_le_log
    (by exact_mod_cast hD : 0 < (D : ℝ)) hDX
  rw [Real.log_pow] at h3
  unfold H
  linarith

theorem fibre_card_le
    (X : ℝ) (s : Finset ℕ) (D h C b : ℕ)
    (K a : ℝ) (d g : ℕ → ℕ)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h)
    (hb : 0 < b) (hC : 1 ≤ C)
    (hs : ∀ p ∈ s, p.Prime ∧
      0 < d p ∧ d p ∣ D ∧ d p ∣ p ^ h - 1)
    (hgd : ∀ p ∈ s, g p ∣ d p)
    (hmax : ∀ p ∈ s, ∀ e,
      e ∣ d p → e ≤ p → e ≤ g p)
    (hm : multiplicityBound s d C K a)
    (hr : rootBlockBound D h C) :
    ((s.filter (fun p => g p = b)).card : ℝ)
    ≤ (C : ℝ) ^ b.primeFactors.card *
      (K * (b : ℝ) ^ (a - 1)
        + 2 * (h : ℝ) * H X * C) := by
  classical
  let U := s.filter (fun p => d p = b)
  let V := s.filter (fun p => g p = b ∧ b < d p)

  have hsub :
      s.filter (fun p => g p = b) ⊆ U ∪ V := by
    intro p hp
    obtain ⟨hpS, he⟩ := Finset.mem_filter.mp hp
    have hle : b ≤ d p := by
      rw [← he]
      exact Nat.le_of_dvd (hs p hpS).2.1
        (hgd p hpS)
    rcases hle.eq_or_lt with heq | hlt
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr
          ⟨hpS, heq.symm⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr
          ⟨hpS, he, hlt⟩))

  have hu :
      (U.card : ℝ) ≤ K * (C : ℝ) ^
        b.primeFactors.card * (b : ℝ) ^ (a - 1) :=
    hm b hb
  have hv := jump_count_filtered s D h C b d g
    hD hb hC hs hgd hmax hr
  have hw := omega_bound_rankin X D h hD hDX

  calc
    _ ≤ (U.card : ℝ) + (V.card : ℝ) := by
      exact_mod_cast
        (Finset.card_le_card hsub).trans
          (Finset.card_union_le U V)
    _ ≤ K * (C : ℝ) ^ b.primeFactors.card *
          (b : ℝ) ^ (a - 1) +
        (2 * (h : ℝ) * H X) *
          (C : ℝ) ^ (b.primeFactors.card + 1) :=
      add_le_add hu
        (hv.trans
          (mul_le_mul_of_nonneg_right hw (by positivity)))
    _ = _ := by rw [pow_succ]; ring

theorem threshold_power
    (Y y a q : ℝ)
    (hY : 0 < Y) (hy : 0 < y) :
    y ^ (-1 + q) *
      (Y ^ (2 : ℝ) * y ^ (a - 1)) ^ q =
    Y ^ (2 * q) * y ^ (-1 + a * q) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hY.le,
      ← Real.rpow_mul hy.le]
  rw [mul_left_comm, ← Real.rpow_add hy]
  rw [show -1 + q + (a - 1) * q =
    -1 + a * q by ring]

theorem threshold_coefficient
    (Y y a K B : ℝ)
    (hY : 1 ≤ Y) (hy : 1 ≤ y)
    (ha : 1 ≤ a)
    (hK : 0 ≤ K) (hB : 0 ≤ B) :
    K * y ^ (a - 1) + B * Y
      ≤ (K + B) * (Y ^ (2 : ℝ) * y ^ (a - 1)) := by
  have hy0 : 0 < y := by linarith
  have hp : 1 ≤ y ^ (a - 1) :=
    Real.one_le_rpow hy (sub_nonneg.mpr ha)
  have hsq : Y ≤ Y ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have h1 :
      y ^ (a - 1) ≤ Y ^ (2 : ℝ) * y ^ (a - 1) :=
    le_mul_of_one_le_left (by positivity)
      (hY.trans hsq)
  have h2 :
      Y ≤ Y ^ (2 : ℝ) * y ^ (a - 1) :=
    hsq.trans
      (le_mul_of_one_le_right
        (Real.rpow_nonneg (by linarith : 0 ≤ Y) _) hp)
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left h1 hK)
    (mul_le_mul_of_nonneg_left h2 hB)

theorem sum_threshold
    (S : Finset ℕ) (b : ℕ)
    (Y R B q : ℝ)
    (hb : 0 < b)
    (hY : 1 ≤ Y)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hbp : ∀ p ∈ S, b ≤ p)
    (hblock : ∀ j,
      ((S.filter (fun p => p / b = j)).card : ℝ) ≤ R)
    (hcard : (S.card : ℝ) ≤ R * B * Y) :
    (∑ p ∈ S, (p : ℝ) ^ (-1 + q))
      ≤ (1 + B) * R * (b : ℝ) ^ (-1 + q) *
          Y ^ q * (1 + Real.log Y) := by
  classical

  let J := ⌊Y⌋₊
  let U : Finset ℕ := S.filter
    (fun p : ℕ => (p : ℝ) ≤ (b : ℝ) * Y)
  let V : Finset ℕ := S.filter
    (fun p : ℕ => ¬ (p : ℝ) ≤ (b : ℝ) * Y)

  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hY0 : 0 < Y := by linarith
  have hJ : 1 ≤ J := Nat.le_floor (by simpa using hY)
  have hJ0 : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hJY : (J : ℝ) ≤ Y := Nat.floor_le hY0.le

  have hU :
      ∀ p ∈ U, b ≤ p ∧ p < (J + 1) * b := by
    intro p hp
    obtain ⟨hpS, hle⟩ := Finset.mem_filter.mp hp
    refine ⟨hbp p hpS, ?_⟩
    have hj : Y < (J : ℝ) + 1 :=
      Nat.lt_floor_add_one Y
    have hr : (p : ℝ) < ((J : ℝ) + 1) * b := by
      calc
        _ ≤ (b : ℝ) * Y := hle
        _ < (b : ℝ) * ((J : ℝ) + 1) :=
          mul_lt_mul_of_pos_left hj hb0
        _ = _ := by ring
    exact_mod_cast hr

  have hUb : ∀ j,
      ((U.filter (fun p => p / b = j)).card : ℝ) ≤ R := by
    intro j
    have hsub :
        U.filter (fun p => p / b = j)
          ⊆ S.filter (fun p => p / b = j) := by
      intro p hp
      obtain ⟨hu, he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, he⟩
    exact le_trans
      (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (hblock j)

  have hlow :
      (∑ p ∈ U, (p : ℝ) ^ (-1 + q))
        ≤ R * (b : ℝ) ^ (-1 + q) *
          (Y ^ q * (1 + Real.log Y)) := by
    apply (sum_below U b J hb hJ R q
      hR hq0 hq1 hU hUb).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hlj : 0 ≤ Real.log J :=
      Real.log_nonneg (by exact_mod_cast hJ)
    exact mul_le_mul
      (Real.rpow_le_rpow hJ0.le hJY hq0)
      (by linarith [Real.log_le_log hJ0 hJY])
      (by linarith)
      (by positivity)

  have hVc : (V.card : ℝ) ≤ R * B * Y := by
    have hsub : V ⊆ S := Finset.filter_subset _ _
    exact (Nat.cast_le.mpr
      (Finset.card_le_card hsub)).trans hcard

  have hshift :
      Y * Y ^ (-1 + q) = Y ^ q := by
    have e : Y ^ q = Y ^ ((1 : ℝ) + (-1 + q)) := by congr 1; ring
    rw [e, Real.rpow_add hY0 1 (-1 + q), Real.rpow_one]

  have hhigh :
      (∑ p ∈ V, (p : ℝ) ^ (-1 + q))
        ≤ R * B * (b : ℝ) ^ (-1 + q) * Y ^ q := by
    calc
      _ ≤ ∑ _p ∈ V, ((b : ℝ) * Y) ^ (-1 + q) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpL :
            (b : ℝ) * Y < (p : ℝ) :=
          lt_of_not_ge (Finset.mem_filter.mp hp).2
        exact Real.rpow_le_rpow_of_nonpos
          (by positivity) hpL.le (by linarith)
      _ = (V.card : ℝ) *
          ((b : ℝ) * Y) ^ (-1 + q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * B * Y * ((b : ℝ) * Y) ^ (-1 + q) :=
        mul_le_mul_of_nonneg_right hVc (by positivity)
      _ = R * B * (b : ℝ) ^ (-1 + q) *
          (Y * Y ^ (-1 + q)) := by
        rw [Real.mul_rpow hb0.le hY0.le]
        ring
      _ = _ := by rw [hshift]

  have he :
      (∑ p ∈ U, (p : ℝ) ^ (-1 + q)) +
      (∑ p ∈ V, (p : ℝ) ^ (-1 + q)) =
      ∑ p ∈ S, (p : ℝ) ^ (-1 + q) := by
    exact Finset.sum_filter_add_sum_filter_not
      S (fun p : ℕ => (p : ℝ) ≤ (b : ℝ) * Y)
        (fun p => (p : ℝ) ^ (-1 + q))

  rw [← he]
  have hl := Real.log_nonneg hY
  have hextra :
      0 ≤ R * B * (b : ℝ) ^ (-1 + q) *
        Y ^ q * Real.log Y := by positivity
  apply (add_le_add hlow hhigh).trans
  linarith only [hextra]

theorem fixed_divisor_input
    (h C : ℕ) (K a : ℝ)
    (hC : 1 ≤ C)
    (hK : 1 ≤ K)
    (ha : 3 / 2 ≤ a) :
    FixedDivisorInput h C K a
      (K + 2 * (C : ℝ) * h + 1) := by
  classical
  intro X hX hu D hD hDX s d hs hm hr

  obtain ⟨hH, hv, _⟩ := rankin_basic X hX hu
  have hH0 : 0 < H X := by linarith
  have hv0 : 0 < v X := by linarith
  have hu0 : 0 < u X := by linarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hlU : 0 ≤ Real.log (u X) :=
    Real.log_nonneg (by linarith)
  have hd0 : 0 ≤ delta a X := by
    unfold delta eta
    positivity
  have hd1 : delta a X ≤ 1 := by
    linarith [delta_half a X ha hX hu]
  have he : a * delta a X = eta X := by
    unfold delta
    field_simp

  have hex : ∀ p ∈ s, ∃ b : ℕ,
      b ∣ d p ∧ b ≤ p ∧
      ∀ e, e ∣ d p → e ≤ p → e ≤ b := by
    intro p hp
    obtain ⟨hpr, hd, _, _⟩ := hs p hp
    let T := (d p).divisors.filter (fun b => b ≤ p)
    have hT : T.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Nat.one_mem_divisors.mpr hd.ne'
      · exact hpr.one_lt.le
    have ht := Finset.mem_filter.mp (T.max'_mem hT)
    refine ⟨T.max' hT,
      Nat.dvd_of_mem_divisors ht.1, ht.2, ?_⟩
    intro e hed hep
    exact T.le_max' e
      (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hed, hd.ne'⟩, hep⟩)

  choose! g hgd hgp hmax using hex

  have hgD : ∀ p ∈ s, g p ∈ D.divisors := by
    intro p hp
    exact Nat.mem_divisors.mpr
      ⟨dvd_trans (hgd p hp) (hs p hp).2.2.1,
        hD.ne'⟩

  refine ⟨g, hgD, ?_⟩
  intro b hb

  have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
  have hbD : b ∣ D := Nat.dvd_of_mem_divisors hb
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb0
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast hb0
  have hlb : 0 ≤ Real.log (b : ℝ) :=
    Real.log_nonneg hb1

  let S := s.filter (fun p => g p = b)
  let Y := H X ^ (2 : ℝ) * (b : ℝ) ^ (a - 1)
  let R := (C : ℝ) ^ b.primeFactors.card
  let B := K + 2 * (h : ℝ) * C

  have hY : 1 ≤ Y := by
    unfold Y
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hH.le (by norm_num))
      (Real.one_le_rpow hb1 (sub_nonneg.mpr ha1))

  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 0 ≤ B := by unfold B; positivity

  have hbp : ∀ p ∈ S, b ≤ p := by
    intro p hp
    obtain ⟨hpS, hgb⟩ := Finset.mem_filter.mp hp
    rw [← hgb]
    exact hgp p hpS

  have hblock : ∀ j,
      ((S.filter (fun p => p / b = j)).card : ℝ)
        ≤ R := by
    intro j
    have hsub :
        S.filter (fun p => p / b = j) ⊆
        (Finset.Ico (j * b) (j * b + b)).filter
          (fun x => x ^ h % b = 1 % b) := by
      intro p hp
      obtain ⟨hpF, hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hgb⟩ := Finset.mem_filter.mp hpF
      have hpr := (hs p hpS).1
      have hbd : b ∣ d p := by
        rw [← hgb]
        exact hgd p hpS
      have hmod := root_mod_of_dvd hpr.pos
        (dvd_trans hbd (hs p hpS).2.2.2)
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hmod⟩
      · rw [← hj]
        exact Nat.div_mul_le_self p b
      · rw [← Nat.succ_mul]
        exact (Nat.div_lt_iff_lt_mul hb0).mp
          (by omega)

    exact (Nat.cast_le.mpr
      (Finset.card_le_card hsub)).trans
        (hr b (j * b) hb0 hbD)

  have hcard : (S.card : ℝ) ≤ R * B * Y := by
    have hc := fibre_card_le X s D h C b K a d g
      hD hDX hb0 hC hs hgd hmax hm hr
    have hcoef := threshold_coefficient
      (H X) (b : ℝ) a K (2 * (h : ℝ) * C)
      hH.le hb1 ha1 hK0 (by positivity)
    calc
      _ ≤ _ := hc
      _ = R * (K * (b : ℝ) ^ (a - 1)
            + (2 * (h : ℝ) * C) * H X) := by
          unfold R
          ring
      _ ≤ R * (B * Y) :=
          mul_le_mul_of_nonneg_left hcoef hR
      _ = _ := by ring

  have hsum := sum_threshold S b Y R B (delta a X)
    hb0 hY hR hB hd0 hd1 hbp hblock hcard

  have hid :
      (b : ℝ) ^ (-1 + delta a X) *
        Y ^ delta a X =
      H X ^ (2 * delta a X) *
        (b : ℝ) ^ (-1 + eta X) := by
    have ht := threshold_power (H X) (b : ℝ) a
      (delta a X) hH0 hbr
    rw [he] at ht
    exact ht

  have hlog :
      1 + Real.log Y ≤
        1 + 2 * v X + a * Real.log b := by
    unfold Y
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hH0,
        Real.log_rpow hbr]
    unfold v
    linarith

  have hAB : 1 + B =
      K + 2 * (C : ℝ) * h + 1 := by
    unfold B
    ring

  calc
    _ ≤ _ := hsum
    _ = (1 + B) * R *
          ((b : ℝ) ^ (-1 + delta a X) *
            Y ^ delta a X) *
          (1 + Real.log Y) := by ring
    _ = (1 + B) * R *
          (H X ^ (2 * delta a X) *
            (b : ℝ) ^ (-1 + eta X)) *
          (1 + Real.log Y) := by rw [hid]
    _ ≤ (1 + B) * R *
          (H X ^ (2 * delta a X) *
            (b : ℝ) ^ (-1 + eta X)) *
          (1 + 2 * v X + a * Real.log b) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by
        rw [hAB]
        unfold R
        ring

theorem euler_target_proved : EulerTarget := by
  intro h C K a _hh hC hK ha ha'
  apply eulerBound_of_fixedDivisor h C K a
    (K + 2 * (C : ℝ) * h + 1)
  · have : 0 ≤ 2 * (C : ℝ) * h := by positivity
    linarith
  · exact ha
  · exact ha'
  · exact fixed_divisor_input h C K a hC hK ha

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.jump_count_filtered
#print axioms PerrinI.Rankin.sum_threshold
#print axioms PerrinI.Rankin.fixed_divisor_input
#print axioms PerrinI.Rankin.euler_target_proved

#print axioms PerrinI.Rankin.euler_target_proved
