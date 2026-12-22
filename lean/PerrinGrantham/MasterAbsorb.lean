module

public import PerrinGrantham.MasterRankin
public import PerrinGrantham.OmegaBound

@[expose] public section

set_option autoImplicit false

/-!
# Master lemma: final absorption of the constants

With `B = X^δ`, `W = exp(2h log C · H/v)` (bound for `C^ω(D)`, `D ≤ X^h`), `E = exp(√H)` (Euler product, ε = 1/2) and
`P = B^((2h+2)δ) = exp((2h+2) δ² H)`:

  `X/B · (5 + K) W E (1 + H) P ≤ rate a X`

once `u ≥ 64`, `log u ≥ 120 (h+1) log C + 1`, `u² ≥ 3840 (h+1)` and `v² ≥ 360 log(5 + K)`.
The gain is `rate / (X/B) = exp(H log u / (6 a v))`; each of the five factors takes at most a fifth of it.
-/

noncomputable section

namespace PerrinI.Rankin

open Real


theorem aux_60 (vx : ℝ) (hv : 4096 ≤ vx) : 60 * vx ≤ vx ^ 3 / 48 := by nlinarith [sq_nonneg vx]

theorem aux_120 (vx Hx : ℝ) (hv : 720 ≤ vx) (hH : vx ^ 3 / 6 ≤ Hx) : 120 * vx ^ 2 ≤ Hx := by
  nlinarith [sq_nonneg vx]

theorem aux_big (ux vx h : ℝ) (hh : 0 ≤ h) (hu2 : 3840 * (h + 1) ≤ ux ^ 2) (hv4 : ux ^ 4 / 24 ≤ vx) :
    90 * (h + 1) * ux ^ 2 ≤ vx := by
  nlinarith [sq_nonneg ux, mul_nonneg (by linarith : (0 : ℝ) ≤ h + 1) (sq_nonneg ux)]

theorem aux_a (a vx : ℝ) (ha2 : a ≤ 2) (hv : 0 ≤ vx) : 30 * a * vx ≤ 60 * vx := by nlinarith

theorem aux_iii (a vx : ℝ) (ha2 : a ≤ 2) : 2 * vx * (30 * a * vx) ≤ 120 * vx ^ 2 := by
  nlinarith [sq_nonneg vx]

theorem aux_iv (a vx : ℝ) (ha2 : a ≤ 2) (hv : 0 ≤ vx) : vx ^ 2 / 360 * (30 * a * vx) ≤ vx ^ 3 / 6 := by
  nlinarith [pow_nonneg hv 3]

theorem aux_sq (q A ux : ℝ) (hqA0 : 0 ≤ q * A) (hqA : q * A ≤ 3 * ux) : q ^ 2 * A ^ 2 ≤ 9 * ux ^ 2 := by
  nlinarith

theorem aux_logu (a vx lu : ℝ) (ha : 3 / 2 ≤ a) (hv : 0 ≤ vx) (hlu : 1 ≤ lu) : 3 * vx ≤ lu * (2 * a * vx) := by
  nlinarith [mul_nonneg hv (by linarith : (0 : ℝ) ≤ lu - 1), mul_nonneg hv (by linarith : (0 : ℝ) ≤ a - 3 / 2)]

theorem master_absorb_five (h : ℕ) (C K a X : ℝ) (hC : 1 ≤ C) (hK : 0 ≤ K) (ha : 3 / 2 ≤ a) (ha2 : a ≤ 2)
    (hX : Real.exp 1 < X) (hu64 : 64 ≤ u X)
    (hlogu : 120 * ((h : ℝ) + 1) * Real.log C + 1 ≤ Real.log (u X))
    (hu2 : 3840 * ((h : ℝ) + 1) ≤ u X ^ 2)
    (hv2 : 360 * Real.log (5 + K) ≤ v X ^ 2) :
    X / X ^ delta a X *
      ((5 + K) * Real.exp (2 * h * Real.log C * H X / v X) * Real.exp (Real.sqrt (H X)) * (1 + H X) *
        Real.exp ((2 * h + 2) * delta a X ^ 2 * H X)) ≤ rate a X := by
  obtain ⟨hH1, hv1, huv⟩ := rankin_basic X hX hu64
  have hX0 : 0 < X := lt_trans (Real.exp_pos _) hX
  set Hx := H X with hHx
  set vx := v X with hvx
  set ux := u X with hux
  have hH0 : 0 < Hx := by linarith
  have hv0 : 0 < vx := by linarith
  have hu0 : 0 < ux := by linarith
  have ha0 : 0 < a := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hhr : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hlu1 : 1 ≤ Real.log ux := by nlinarith
  have hlu_le : Real.log ux ≤ ux := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  -- exponential identities
  have hexpv : Real.exp vx = Hx := by rw [hvx]; unfold v; exact Real.exp_log hH0
  have hexpu : Real.exp ux = vx := by rw [hux]; unfold u; exact Real.exp_log hv0
  have hH3 : vx ^ 3 / 6 ≤ Hx := by
    have := Real.pow_div_factorial_le_exp vx hv0.le 3
    rw [hexpv] at this; norm_num [Nat.factorial] at this ⊢; linarith
  have hv4 : ux ^ 4 / 24 ≤ vx := by
    have := Real.pow_div_factorial_le_exp ux hu0.le 4
    rw [hexpu] at this; norm_num [Nat.factorial] at this ⊢; linarith
  have hsqrtH : vx ^ 3 / 48 ≤ Real.sqrt Hx := by
    have hs : Real.sqrt Hx = Real.exp (vx / 2) := by
      rw [← hexpv, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf
    have := Real.pow_div_factorial_le_exp (vx / 2) (by positivity) 3
    rw [hs]; norm_num [Nat.factorial] at this ⊢; nlinarith
  have hv_big : 4096 ≤ vx := by nlinarith
  -- the gain G
  set G := Hx * Real.log ux / (6 * a * vx) with hG
  have hA30 : 0 < 30 * a * vx := by positivity
  have hG5 : G / 5 = Hx * Real.log ux / (30 * a * vx) := by
    rw [hG]; field_simp; ring
  have hHlog : Hx ≤ Hx * Real.log ux := le_mul_of_one_le_right hH0.le hlu1
  have hv720 : 720 ≤ vx := by linarith
  have h120 : 120 * vx ^ 2 ≤ Hx := aux_120 vx Hx hv720 hH3
  -- (i) w ≤ G/5
  have h1 : 2 * h * Real.log C * Hx / vx ≤ G / 5 := by
    rw [hG5, le_div_iff₀ hA30]
    have e : 2 * h * Real.log C * Hx / vx * (30 * a * vx) = (60 * a * h * Real.log C) * Hx := by
      field_simp; ring
    rw [e]
    have hc : 60 * a * h * Real.log C ≤ Real.log ux := by
      have := mul_nonneg (sub_nonneg.mpr ha2) (mul_nonneg hhr hlogC)
      nlinarith
    calc (60 * a * h * Real.log C) * Hx ≤ Real.log ux * Hx := mul_le_mul_of_nonneg_right hc hH0.le
      _ = Hx * Real.log ux := by ring
  -- (ii) √H ≤ G/5
  have h2 : Real.sqrt Hx ≤ G / 5 := by
    have hsq : Real.sqrt Hx * Real.sqrt Hx = Hx := Real.mul_self_sqrt hH0.le
    have hs0 : 0 < Real.sqrt Hx := Real.sqrt_pos.mpr hH0
    have h60' : 60 * vx ≤ vx ^ 3 / 48 := aux_60 vx hv_big
    have h60 : 60 * vx ≤ Real.sqrt Hx := h60'.trans hsqrtH
    have hA : 30 * a * vx ≤ Real.sqrt Hx * Real.log ux := by
      calc 30 * a * vx ≤ 60 * vx := aux_a a vx ha2 hv0.le
        _ ≤ Real.sqrt Hx := h60
        _ ≤ Real.sqrt Hx * Real.log ux := le_mul_of_one_le_right hs0.le hlu1
    rw [hG5, le_div_iff₀ hA30]
    calc Real.sqrt Hx * (30 * a * vx) ≤ Real.sqrt Hx * (Real.sqrt Hx * Real.log ux) :=
          mul_le_mul_of_nonneg_left hA hs0.le
      _ = Hx * Real.log ux := by rw [← mul_assoc, hsq]
  -- (iii) log(1+H) ≤ G/5
  have h3 : Real.log (1 + Hx) ≤ G / 5 := by
    have hl : Real.log (1 + Hx) ≤ 2 * vx := by
      have hle : Real.log (1 + Hx) ≤ Real.log (2 * Hx) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hH0.ne'] at hle
      have hlv : Real.log Hx = vx := rfl
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    refine hl.trans ?_
    rw [hG5, le_div_iff₀ hA30]
    have : 2 * vx * (30 * a * vx) ≤ 120 * vx ^ 2 := aux_iii a vx ha2
    linarith
  -- (iv) log(5+K) ≤ G/5
  have h4 : Real.log (5 + K) ≤ G / 5 := by
    have hG' : vx ^ 2 / 360 ≤ G / 5 := by
      rw [hG5, le_div_iff₀ hA30]
      have : vx ^ 2 / 360 * (30 * a * vx) ≤ vx ^ 3 / 6 := aux_iv a vx ha2 hv0.le
      linarith
    linarith
  -- (v) (2h+2) δ² H ≤ G/5
  have h5 : (2 * h + 2) * delta a X ^ 2 * Hx ≤ G / 5 := by
    have hδ : delta a X = (ux + Real.log ux / 2) / vx / a := by
      unfold delta eta; rfl
    set q := delta a X with hq
    have hq0 : 0 ≤ q := by rw [hδ]; positivity
    have hA2 : 0 < 2 * a * vx := by positivity
    have hqA : q * (2 * a * vx) ≤ 3 * ux := by
      have e : q * (2 * a * vx) = 2 * ux + Real.log ux := by rw [hδ]; field_simp
      rw [e]; linarith
    have hq2 : q ^ 2 * (2 * a * vx) ^ 2 ≤ 9 * ux ^ 2 := aux_sq q (2 * a * vx) ux (mul_nonneg hq0 hA2.le) hqA
    have hbig : 90 * ((h : ℝ) + 1) * ux ^ 2 ≤ vx := aux_big ux vx h hhr hu2 hv4
    have key : (2 * h + 2) * q ^ 2 * (30 * a * vx) ≤ Real.log ux := by
      apply le_of_mul_le_mul_right _ hA2
      calc (2 * h + 2) * q ^ 2 * (30 * a * vx) * (2 * a * vx)
          = 15 * (2 * h + 2) * (q ^ 2 * (2 * a * vx) ^ 2) := by ring
        _ ≤ 15 * (2 * h + 2) * (9 * ux ^ 2) := by gcongr
        _ = 270 * ((h : ℝ) + 1) * ux ^ 2 := by ring
        _ ≤ 3 * vx := by linarith
        _ ≤ Real.log ux * (2 * a * vx) := aux_logu a vx (Real.log ux) ha hv0.le hlu1
    rw [hG5, le_div_iff₀ hA30]
    calc (2 * h + 2) * q ^ 2 * Hx * (30 * a * vx) = Hx * ((2 * h + 2) * q ^ 2 * (30 * a * vx)) := by ring
      _ ≤ Hx * Real.log ux := mul_le_mul_of_nonneg_left key hH0.le
  -- assemble: S ≤ exp(L) ≤ exp(G)
  have hS : (5 + K) * Real.exp (2 * h * Real.log C * Hx / vx) * Real.exp (Real.sqrt Hx) * (1 + Hx) *
      Real.exp ((2 * h + 2) * delta a X ^ 2 * Hx) ≤ Real.exp G := by
    have e : (5 + K) * Real.exp (2 * h * Real.log C * Hx / vx) * Real.exp (Real.sqrt Hx) * (1 + Hx) *
        Real.exp ((2 * h + 2) * delta a X ^ 2 * Hx) =
        Real.exp (Real.log (5 + K) + 2 * h * Real.log C * Hx / vx + Real.sqrt Hx + Real.log (1 + Hx) +
          (2 * h + 2) * delta a X ^ 2 * Hx) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith),
        Real.exp_log (by linarith)]
    rw [e]
    apply Real.exp_le_exp.mpr
    linarith
  have hgain : X / X ^ delta a X * Real.exp G = rate a X := by
    have hδ : delta a X = (ux + Real.log ux / 2) / vx / a := by unfold delta eta; rfl
    rw [Real.rpow_def_of_pos hX0]
    unfold rate
    rw [← hHx, ← hvx, ← hux]
    have e1 : Real.log X = Hx := rfl
    rw [e1, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hG, hδ]
    field_simp
    ring
  calc X / X ^ delta a X *
      ((5 + K) * Real.exp (2 * h * Real.log C * Hx / vx) * Real.exp (Real.sqrt Hx) * (1 + Hx) *
        Real.exp ((2 * h + 2) * delta a X ^ 2 * Hx))
      ≤ X / X ^ delta a X * Real.exp G := by
        apply mul_le_mul_of_nonneg_left hS
        positivity
    _ = rate a X := hgain

theorem aux_W2 (c Hx vx : ℝ) (hc : 1 ≤ c) (hv : 4096 ≤ vx) (hH3 : vx ^ 3 / 6 ≤ Hx) :
    2 * vx ≤ 2 * c * Hx / vx := by
  have hv0 : 0 < vx := by linarith
  rw [le_div_iff₀ hv0]
  have h1 : vx ^ 2 ≤ Hx := by nlinarith [sq_nonneg vx]
  have h2 : 0 ≤ Hx := by nlinarith [sq_nonneg vx]
  nlinarith

theorem aux_delta_sq (a ux vx lu : ℝ) (ha : 3 / 2 ≤ a) (hu : 0 < ux) (hv : 0 < vx) (hlu : lu ≤ ux)
    (huv : ux * ux ≤ vx) (hlu0 : 0 ≤ lu) :
    ((ux + lu / 2) / vx / a) ^ 2 ≤ 1 / vx := by
  have ha0 : 0 < a := by linarith
  have hq : (ux + lu / 2) / vx / a ≤ ux / vx := by
    rw [div_div, div_le_div_iff₀ (by positivity) hv]
    have h1 : ux + lu / 2 ≤ a * ux := by
      have := mul_le_mul_of_nonneg_right ha hu.le; linarith
    calc (ux + lu / 2) * vx ≤ (a * ux) * vx := mul_le_mul_of_nonneg_right h1 hv.le
      _ = ux * (vx * a) := by ring
  have hq0 : 0 ≤ (ux + lu / 2) / vx / a := by positivity
  calc ((ux + lu / 2) / vx / a) ^ 2 ≤ (ux / vx) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    _ = ux * ux / (vx * vx) := by ring
    _ ≤ vx / (vx * vx) := by gcongr
    _ = 1 / vx := by field_simp


theorem aux_hv1 (vx Hx : ℝ) (hv : 4096 ≤ vx) (hH3 : vx ^ 3 / 6 ≤ Hx) : vx ≤ Hx := by nlinarith [sq_nonneg vx]

theorem aux_bracket (W Hx P Q K : ℝ) (hW1 : 1 ≤ W) (h1H : 1 + Hx ≤ W ^ 2) (hPQ : P ≤ Q) (hP1 : 0 ≤ P)
    (hQ1 : 1 ≤ Q) (hK : 1 ≤ K) (hH : 0 ≤ Hx) :
    1 + 2 * W * (1 + Hx) + 2 * W ^ 2 * (1 + Hx) * P + K * W ≤ (K + 5) * W ^ 4 * Q := by
  have w2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  have w3 : W ≤ W ^ 3 := by nlinarith
  have w4 : W ^ 3 ≤ W ^ 4 := by nlinarith
  have q4 : W ^ 4 ≤ W ^ 4 * Q := le_mul_of_one_le_right (by positivity) hQ1
  have t1 : 1 ≤ W ^ 4 * Q := by nlinarith
  have t2 : 2 * W * (1 + Hx) ≤ 2 * (W ^ 4 * Q) := by
    have : W * (1 + Hx) ≤ W * W ^ 2 := mul_le_mul_of_nonneg_left h1H (by linarith)
    nlinarith
  have t3 : 2 * W ^ 2 * (1 + Hx) * P ≤ 2 * (W ^ 4 * Q) := by
    have h4 : W ^ 2 * (1 + Hx) ≤ W ^ 4 := by
      have := mul_le_mul_of_nonneg_left h1H (by positivity : (0 : ℝ) ≤ W ^ 2); nlinarith
    have := mul_le_mul h4 hPQ hP1 (by positivity)
    nlinarith
  have t4 : K * W ≤ K * (W ^ 4 * Q) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  nlinarith

theorem aux_gain (K c h a lu Hx vx : ℝ) (hK : 1 ≤ K) (hc : 1 ≤ c) (hh : 0 ≤ h) (ha : 0 < a) (ha' : a ≤ 2)
    (hH : 0 < Hx) (hv : 0 < vx) (hbig : 12 * (K + 6 + 4 * c + 2 * h) ≤ lu) :
    (K + 6 + 4 * c + 2 * h) * Hx / vx ≤ Hx * lu / (6 * a * vx) := by
  rw [div_le_div_iff₀ hv (by positivity)]
  have hpos : 0 ≤ K + 6 + 4 * c + 2 * h := by linarith
  have hk : (K + 6 + 4 * c + 2 * h) * (6 * a) ≤ lu := by
    have := mul_le_mul_of_nonneg_left ha' hpos; nlinarith
  calc (K + 6 + 4 * c + 2 * h) * Hx * (6 * a * vx) = (Hx * vx) * ((K + 6 + 4 * c + 2 * h) * (6 * a)) := by ring
    _ ≤ (Hx * vx) * lu := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = Hx * lu * vx := by ring

/-- **Absorption, in the form agreed with Astra** (`W = exp(c H/v)` bounds both `C^ω(D)` and the Euler products). -/
theorem master_absorb (h : ℕ) (K a c X : ℝ)
    (hK : 1 ≤ K) (ha : 3/2 ≤ a) (ha' : a ≤ 2)
    (hc : 1 ≤ c) (hX : Real.exp 1 < X) (hu : 64 ≤ u X)
    (hbig : 12 * (K + 6 + 4*c + 2*(h:ℝ)) ≤ Real.log (u X)) :
    let B := X ^ delta a X
    let W := Real.exp (c * H X / v X)
    let Z := X / B ^ (2*h+2)
    X / B + 2 * (X/B) * W * (1 + Real.log X) +
      2 * X * W * (Z ^ (-delta a X) * W) * (1 + Real.log X) +
      K * W * (X/B) ≤ rate a X := by
  intro B W Z
  obtain ⟨hH1, hv1, huv⟩ := rankin_basic X hX hu
  have hX0 : 0 < X := lt_trans (Real.exp_pos _) hX
  set Hx := H X with hHx
  set vx := v X with hvx
  set ux := u X with hux
  have hH0 : 0 < Hx := by linarith
  have hv0 : 0 < vx := by linarith
  have hu0 : 0 < ux := by linarith
  have ha0 : 0 < a := by linarith
  have hlogX : Real.log X = Hx := rfl
  have hhr : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hlu0 : 0 ≤ Real.log ux := Real.log_nonneg (by linarith)
  have hlu_le : Real.log ux ≤ ux := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hexpv : Real.exp vx = Hx := by rw [hvx]; unfold v; exact Real.exp_log hH0
  have hexpu : Real.exp ux = vx := by rw [hux]; unfold u; exact Real.exp_log hv0
  have hH3 : vx ^ 3 / 6 ≤ Hx := by
    have := Real.pow_div_factorial_le_exp vx hv0.le 3
    rw [hexpv] at this; norm_num [Nat.factorial] at this ⊢; linarith
  have hv_big : 4096 ≤ vx := by
    have := mul_le_mul hu hu (by norm_num) (by linarith); linarith
  have hHv1 : 1 ≤ Hx / vx := by
    rw [le_div_iff₀ hv0, one_mul]; exact aux_hv1 vx Hx hv_big hH3
  -- δ and the pieces
  set δ := delta a X with hδdef
  have hδ : δ = (ux + Real.log ux / 2) / vx / a := by rw [hδdef]; unfold delta eta; rfl
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hδ2 : δ ^ 2 ≤ 1 / vx := by rw [hδ]; exact aux_delta_sq a ux vx _ ha hu0 hv0 hlu_le huv hlu0
  have hB : B = Real.exp (δ * Hx) := by
    show X ^ δ = _
    rw [Real.rpow_def_of_pos hX0, hlogX, mul_comm]
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have hlogB : Real.log B = δ * Hx := by rw [hB, Real.log_exp]
  have hZ0 : 0 < Z := by show 0 < X / B ^ (2 * h + 2); positivity
  have hlogZ : Real.log Z = Hx - (2 * h + 2) * (δ * Hx) := by
    show Real.log (X / B ^ (2 * h + 2)) = _
    rw [Real.log_div hX0.ne' (by positivity), Real.log_pow, hlogB, hlogX]; push_cast; ring
  have hBZ : B * Z ^ (-δ) = Real.exp ((2 * h + 2) * δ ^ 2 * Hx) := by
    rw [Real.rpow_def_of_pos hZ0, hlogZ, hB, ← Real.exp_add]; congr 1; ring
  have hP : B * Z ^ (-δ) ≤ Real.exp ((2 * h + 2) * Hx / vx) := by
    rw [hBZ]; apply Real.exp_le_exp.mpr
    have hh0 : (0 : ℝ) ≤ 2 * h + 2 := by positivity
    calc (2 * h + 2) * δ ^ 2 * Hx ≤ (2 * h + 2) * (1 / vx) * Hx := by gcongr
      _ = (2 * h + 2) * Hx / vx := by ring
  -- W facts
  have hW : W = Real.exp (c * Hx / vx) := rfl
  have hW1 : 1 ≤ W := by rw [hW]; exact Real.one_le_exp_iff.mpr (by positivity)
  have h1H : 1 + Hx ≤ W ^ 2 := by
    have hl : Real.log (1 + Hx) ≤ 2 * vx := by
      have hle : Real.log (1 + Hx) ≤ Real.log (2 * Hx) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hH0.ne'] at hle
      have hlv : Real.log Hx = vx := rfl
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have h2 := aux_W2 c Hx vx hc hv_big hH3
    calc 1 + Hx = Real.exp (Real.log (1 + Hx)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (2 * c * Hx / vx) := Real.exp_le_exp.mpr (hl.trans h2)
      _ = W ^ 2 := by rw [hW, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hK5 : K + 5 ≤ Real.exp ((K + 4) * Hx / vx) := by
    have := Real.add_one_le_exp ((K + 4) * Hx / vx)
    have : K + 4 ≤ (K + 4) * Hx / vx := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_right (by linarith) hHv1
    linarith
  -- rewrite the left side as (X/B) * bracket
  set R := X / B with hR
  have hR0 : 0 < R := by positivity
  have hXRB : X = R * B := by rw [hR]; field_simp
  set P := B * Z ^ (-δ) with hPdef
  have hP1 : 0 ≤ P := mul_nonneg hB0.le (Real.rpow_nonneg hZ0.le _)
  set Q := Real.exp ((2 * h + 2) * Hx / vx) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_exp_iff.mpr (by positivity)
  have hLHS : R + 2 * R * W * (1 + Real.log X) + 2 * X * W * (Z ^ (-δ) * W) * (1 + Real.log X) + K * W * R
      = R * (1 + 2 * W * (1 + Hx) + 2 * W ^ 2 * (1 + Hx) * P + K * W) := by
    rw [hlogX, hXRB, hPdef]; ring
  -- bracket ≤ (K+5) W^4 Q
  have hW0 : 0 ≤ W := by linarith
  have hb : 1 + 2 * W * (1 + Hx) + 2 * W ^ 2 * (1 + Hx) * P + K * W ≤ (K + 5) * W ^ 4 * Q :=
    aux_bracket W Hx P Q K hW1 h1H hP hP1 hQ1 hK hH0.le
  have hb2 : (K + 5) * W ^ 4 * Q ≤ Real.exp ((K + 6 + 4 * c + 2 * h) * Hx / vx) := by
    have e : Real.exp ((K + 6 + 4 * c + 2 * h) * Hx / vx) =
        Real.exp ((K + 4) * Hx / vx) * W ^ 4 * Q := by
      rw [hW, hQ, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e]
    gcongr
  -- the gain
  set G := Hx * Real.log ux / (6 * a * vx) with hG
  have hgainle : (K + 6 + 4 * c + 2 * h) * Hx / vx ≤ G := by
    rw [hG]; exact aux_gain K c h a (Real.log ux) Hx vx hK hc hhr ha0 ha' hH0 hv0 hbig
  have hrate : R * Real.exp G = rate a X := by
    unfold rate
    rw [← hHx, ← hvx, ← hux, hR, hB, div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hG, hδ]
    field_simp
    ring
  calc R + 2 * R * W * (1 + Real.log X) + 2 * X * W * (Z ^ (-δ) * W) * (1 + Real.log X) + K * W * R
      = R * (1 + 2 * W * (1 + Hx) + 2 * W ^ 2 * (1 + Hx) * P + K * W) := hLHS
    _ ≤ R * Real.exp ((K + 6 + 4 * c + 2 * h) * Hx / vx) :=
        mul_le_mul_of_nonneg_left (hb.trans hb2) hR0.le
    _ ≤ R * Real.exp G := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgainle) hR0.le
    _ = rate a X := hrate

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.master_absorb_five
#print axioms PerrinI.Rankin.master_absorb
