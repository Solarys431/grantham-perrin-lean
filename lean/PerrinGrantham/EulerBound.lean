module

public import PerrinGrantham.DivisorEuler

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

/-- Input supplied by the maximal-divisor argument. -/
def FixedDivisorInput
    (h C : ℕ) (K a A : ℝ) : Prop :=
  ∀ X : ℝ, Real.exp 1 < X → 64 ≤ u X →
  ∀ D : ℕ, 0 < D → (D : ℝ) ≤ X ^ h →
  ∀ s : Finset ℕ, ∀ d : ℕ → ℕ,
    (∀ p ∈ s, p.Prime ∧
      0 < d p ∧ d p ∣ D ∧ d p ∣ p ^ h - 1) →
    multiplicityBound s d C K a →
    rootBlockBound D h C →
    ∃ g : ℕ → ℕ,
      (∀ p ∈ s, g p ∈ D.divisors) ∧
      ∀ b ∈ D.divisors,
        (∑ p ∈ s.filter (fun p => g p = b),
          (p : ℝ) ^ (-1 + delta a X))
        ≤ A * (C : ℝ) ^ b.primeFactors.card *
            H X ^ (2 * delta a X) *
            (b : ℝ) ^ (-1 + eta X) *
            (1 + 2 * v X + a * Real.log b)

theorem inv_one_sub_le_exp
    {z : ℝ} (hz : 0 ≤ z)
    (hu : z ≤ 3 / 4) :
    (1 - z)⁻¹ ≤ Real.exp (4 * z) := by
  have h : 0 < 1 - z := by linarith
  rw [inv_eq_one_div, div_le_iff₀ h]
  calc
    (1 : ℝ) ≤ (4 * z + 1) * (1 - z) := by
      nlinarith [mul_nonneg hz
        (show 0 ≤ 3 - 4 * z by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp _) h.le

theorem inv_prod_le_exp
    {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ p ∈ s, 0 ≤ z p)
    (hu : ∀ p ∈ s, z p ≤ 3 / 4) :
    (∏ p ∈ s, (1 - z p)⁻¹)
      ≤ Real.exp (4 * ∑ p ∈ s, z p) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    exact inv_nonneg.mpr (by linarith [hu p hp])
  · intro p hp
    exact inv_one_sub_le_exp (hz p hp) (hu p hp)

theorem eulerProd_le
    (s : Finset ℕ) (a X : ℝ)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : delta a X ≤ 1 / 2) :
    eulerProd s a X ≤
      Real.exp (4 * ∑ p ∈ s,
        (p : ℝ) ^ (-1 + delta a X)) := by
  unfold eulerProd
  apply inv_prod_le_exp
  · intro p hp
    exact (prime_weight_small (hs p hp) hd).1.le
  · intro p hp
    exact (prime_weight_small (hs p hp) hd).2

theorem log_absorb
    (V y a : ℝ)
    (hV : 1 ≤ V)
    (hy : 1 ≤ y)
    (ha : a ≤ 2) :
    1 + 2 * V + a * Real.log y
      ≤ 5 * V * y ^ (1 / V) := by
  have hV0 : 0 < V := by linarith
  have hy0 : 0 < y := by linarith
  have hl := Real.log_nonneg hy

  have he : Real.log y ≤ V * y ^ (1 / V) := by
    have hex := Real.add_one_le_exp
      (Real.log y * (1 / V))
    have ht :
        Real.log y * (1 / V)
        ≤ Real.exp (Real.log y * (1 / V)) := by
      linarith
    have hm := mul_le_mul_of_nonneg_left ht hV0.le
    rw [Real.rpow_def_of_pos hy0]
    calc
      _ = V * (Real.log y * (1 / V)) := by
        field_simp
      _ ≤ _ := hm

  have hr : 1 ≤ y ^ (1 / V) :=
    Real.one_le_rpow hy (by positivity)
  have hm := mul_le_mul_of_nonneg_left hr hV0.le
  have ha' := mul_le_mul_of_nonneg_right ha hl
  nlinarith

theorem sum_all_fibres
    (C D : ℕ) (A a X : ℝ)
    (s : Finset ℕ) (g : ℕ → ℕ)
    (hA : 0 ≤ A)
    (ha : a ≤ 2)
    (hH : 0 < H X)
    (hv : 1 ≤ v X)
    (hmap : ∀ p ∈ s, g p ∈ D.divisors)
    (hf : ∀ b ∈ D.divisors,
      (∑ p ∈ s.filter (fun p => g p = b),
        (p : ℝ) ^ (-1 + delta a X))
      ≤ A * (C : ℝ) ^ b.primeFactors.card *
          H X ^ (2 * delta a X) *
          (b : ℝ) ^ (-1 + eta X) *
          (1 + 2 * v X + a * Real.log b)) :
    (∑ p ∈ s, (p : ℝ) ^ (-1 + delta a X))
      ≤ 5 * A * v X * H X ^ (2 * delta a X) *
          divWeightSum C (tau X) D := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmap
    (fun p : ℕ => (p : ℝ) ^ (-1 + delta a X))]
  unfold divWeightSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb0
  have hb1 : 1 ≤ (b : ℝ) := by
    exact_mod_cast hb0
  have hl := log_absorb (v X) (b : ℝ) a hv hb1 ha
  have hm :
      0 ≤ A * (C : ℝ) ^ b.primeFactors.card *
        H X ^ (2 * delta a X) *
        (b : ℝ) ^ (-1 + eta X) := by
    positivity

  calc
    _ ≤ _ := hf b hb
    _ ≤ A * (C : ℝ) ^ b.primeFactors.card *
          H X ^ (2 * delta a X) *
          (b : ℝ) ^ (-1 + eta X) *
          (5 * v X * (b : ℝ) ^ (1 / v X)) :=
      mul_le_mul_of_nonneg_left hl hm
    _ = _ := by
      have hr : (b : ℝ) ^ (-1 + tau X) = (b : ℝ) ^ (-1 + eta X) * (b : ℝ) ^ (1 / v X) := by
        rw [← Real.rpow_add hbR]
        congr 1
        unfold tau
        ring
      unfold divWeight
      rw [hr]
      ring

theorem rankin_basic
    (X : ℝ)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    1 < H X ∧
    1 ≤ v X ∧
    u X * u X ≤ v X := by
  have hX0 : 0 < X := lt_trans (Real.exp_pos _) hX
  have hH : 1 < H X := by
    unfold H
    exact (Real.lt_log_iff_exp_lt hX0).mpr hX
  have hv : 0 < v X := Real.log_pos hH
  have hev : Real.exp (u X) = v X :=
    Real.exp_log hv
  have hsq : u X * u X ≤ v X := by
    have he := exp_half_ge_sq (u X) hu
    have he' : Real.exp (u X / 2) ≤ Real.exp (u X) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hev] at he'
    exact he.trans he'
  exact ⟨hH, by nlinarith, hsq⟩

theorem delta_half
    (a X : ℝ)
    (ha : 3 / 2 ≤ a)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    delta a X ≤ 1 / 2 := by
  obtain ⟨_, hv, _⟩ := rankin_basic X hX hu
  have hv0 : 0 < v X := by linarith
  have ha0 : 0 < a := by linarith
  have ht := tau_le_half X hX hu
  have he : eta X ≤ 1 / 2 := by
    unfold tau at ht
    have : 0 < 1 / v X := by positivity
    linarith
  unfold delta
  rw [div_le_iff₀ ha0]
  linarith

theorem delta_log_bound
    (a X : ℝ)
    (ha : 3 / 2 ≤ a)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X) :
    2 * delta a X * v X ≤ 2 * u X := by
  obtain ⟨_, hv, _⟩ := rankin_basic X hX hu
  have hv0 : 0 < v X := by linarith
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u X := by linarith
  have he :
      a * (2 * delta a X * v X) =
        2 * u X + Real.log (u X) := by
    unfold delta eta
    field_simp
    <;> ring
  have hl := Real.log_le_sub_one_of_pos hu0
  apply (mul_le_mul_iff_right₀ ha0).mp
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right ha hu0.le]

theorem rankin_absorb
    (A M a X ε : ℝ)
    (hA : 1 ≤ A)
    (ha : 3 / 2 ≤ a)
    (hX : Real.exp 1 < X)
    (hu : 64 ≤ u X)
    (hbig : 20 * A + 3 + M ≤
      ε * Real.sqrt (u X)) :
    20 * A * v X * H X ^ (2 * delta a X) *
      Real.exp (M * v X / Real.sqrt (u X))
      ≤ H X ^ ε := by
  obtain ⟨hH, hv, hsq⟩ := rankin_basic X hX hu
  have hH0 : 0 < H X := by linarith
  have hv0 : 0 < v X := by linarith
  have hu0 : 0 < u X := by linarith
  have hA0 : 0 < A := by linarith
  have hs : 0 < Real.sqrt (u X) :=
    Real.sqrt_pos.2 hu0

  have hsu : Real.sqrt (u X) ≤ u X := by
    nlinarith [Real.sq_sqrt hu0.le,
      Real.sqrt_nonneg (u X)]

  have huv : u X ≤ v X / Real.sqrt (u X) := by
    rw [le_div_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left hsu hu0.le).trans hsq

  have hlogA : Real.log (20 * A) ≤ 20 * A :=
    (Real.log_le_sub_one_of_pos
      (by positivity : 0 < 20 * A)).trans (by linarith)

  have hd := delta_log_bound a X ha hX hu

  have hpref :
      Real.log (20 * A) + u X +
        2 * delta a X * v X
      ≤ (20 * A + 3) *
          (v X / Real.sqrt (u X)) := by
    calc
      _ ≤ 20 * A + 3 * u X := by linarith
      _ ≤ (20 * A + 3) * u X := by
        nlinarith [mul_le_mul_of_nonneg_left
          (show 1 ≤ u X by linarith) hA0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left huv
        (by positivity)

  apply (Real.log_le_log_iff
    (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hH0,
      Real.log_exp,
      Real.log_rpow hH0]

  change Real.log (20 * A) + u X +
      2 * delta a X * v X +
      M * v X / Real.sqrt (u X) ≤ ε * v X

  calc
    _ ≤ (20 * A + 3) *
          (v X / Real.sqrt (u X)) +
          M * v X / Real.sqrt (u X) :=
      add_le_add_left hpref _
    _ = (20 * A + 3 + M) *
          (v X / Real.sqrt (u X)) := by ring
    _ ≤ (ε * Real.sqrt (u X)) *
          (v X / Real.sqrt (u X)) :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by field_simp

def rankinThreshold (B ε : ℝ) : ℝ :=
  Real.exp (Real.exp (Real.exp
    (max 64 ((B / ε) ^ 2))))

theorem rankinThreshold_gt_one (B ε : ℝ) :
    1 < rankinThreshold B ε := by
  unfold rankinThreshold
  exact Real.one_lt_exp_iff.mpr (Real.exp_pos _)

theorem rankinThreshold_spec
    (B ε X : ℝ)
    (hε : 0 < ε)
    (hX : rankinThreshold B ε ≤ X) :
    Real.exp 1 < X ∧
    64 ≤ u X ∧
    B ≤ ε * Real.sqrt (u X) := by
  let Y := max 64 ((B / ε) ^ 2)
  have hY : 64 ≤ Y := le_max_left _ _
  have hx :
      Real.exp (Real.exp (Real.exp Y)) ≤ X := hX
  have hx0 : 0 < X :=
    lt_of_lt_of_le (Real.exp_pos _) hx

  have h1 : Real.exp (Real.exp Y) ≤ H X := by
    unfold H
    exact (Real.le_log_iff_exp_le hx0).mpr hx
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

  have hX' : Real.exp 1 < X := by
    have he : 1 < Real.exp (Real.exp Y) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    exact lt_of_lt_of_le (Real.exp_lt_exp.mpr he) hx

  have hs : (B / ε) ^ 2 ≤ u X :=
    (le_max_right _ _).trans h3
  have hb : B / ε ≤ Real.sqrt (u X) :=
    Real.le_sqrt_of_sq_le hs
  have hh := (div_le_iff₀ hε).mp hb
  exact ⟨hX', hY.trans h3, by simpa [mul_comm] using hh⟩

theorem eulerBound_of_fixedDivisor
    (h C : ℕ) (K a A : ℝ)
    (hA : 1 ≤ A)
    (ha : 3 / 2 ≤ a)
    (ha' : a ≤ 2)
    (hf : FixedDivisorInput h C K a A) :
    EulerBound h C K a := by
  intro ε hε
  let M := 4 * (C : ℝ) * (72 + 3 * (h : ℝ))
  let B := 20 * A + 3 + M
  refine ⟨rankinThreshold B ε,
    rankinThreshold_gt_one B ε, ?_⟩

  intro X hx D hD hDX s d hs hm hr
  obtain ⟨hX, hu, hbig⟩ :=
    rankinThreshold_spec B ε X hε hx
  obtain ⟨g, hmap, hfixed⟩ :=
    hf X hX hu D hD hDX s d hs hm hr

  obtain ⟨hH, hv, _⟩ := rankin_basic X hX hu
  have hH0 : 0 < H X := by linarith
  have hv0 : 0 < v X := by linarith
  have hA0 : 0 < A := by linarith

  have hsum :=
    sum_all_fibres C D A a X s g hA0.le ha'
      hH0 hv hmap hfixed

  have hdiv :
      divWeightSum C (tau X) D ≤
        Real.exp (M * v X / Real.sqrt (u X)) :=
    divisor_euler_bound X h C D hX hu hD hDX

  have hfactor :
      0 ≤ 5 * A * v X * H X ^ (2 * delta a X) :=
    by positivity

  have htotal :
      4 * (∑ p ∈ s, (p : ℝ) ^ (-1 + delta a X))
        ≤ H X ^ ε := by
    calc
      _ ≤ 4 * (5 * A * v X * H X ^ (2 * delta a X) *
            divWeightSum C (tau X) D) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 4 * (5 * A * v X * H X ^ (2 * delta a X) *
            Real.exp (M * v X / Real.sqrt (u X))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdiv hfactor)
          (by norm_num)
      _ = 20 * A * v X * H X ^ (2 * delta a X) *
            Real.exp (M * v X / Real.sqrt (u X)) := by ring
      _ ≤ _ := rankin_absorb A M a X ε
        hA ha hX hu hbig

  exact (eulerProd_le s a X
    (fun p hp => (hs p hp).1)
    (delta_half a X ha hX hu)).trans
      (Real.exp_le_exp.mpr htotal)

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.log_absorb
#print axioms PerrinI.Rankin.sum_all_fibres
#print axioms PerrinI.Rankin.rankin_absorb
#print axioms PerrinI.Rankin.rankinThreshold_spec
#print axioms PerrinI.Rankin.eulerBound_of_fixedDivisor

#print axioms PerrinI.Rankin.eulerBound_of_fixedDivisor
