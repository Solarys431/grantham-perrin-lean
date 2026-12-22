module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Three inert prime factors (Astra's Lemma 5), real-variable core

Write `H0 = r^2 / (p q)` and `y = r / q`. With `1 < y` and `y^2 ≤ H0`, the quantity
`H0 (1 + 1/y + 1/y^2) + y + 1 + y^2 / H0` is at most its value at `y = 1`, namely `3 H0 + 2 + 1/H0`.
-/

namespace PerrinI

/-- Monotonicity step: for `1 ≤ y` and `y^2 ≤ H`, `g(y) ≤ g(1)`. -/
theorem g_le_g_one (H y : ℝ) (hH : 1 < H) (hy : 1 ≤ y) (hyH : y ^ 2 ≤ H) :
    H * (1 + 1 / y + 1 / y ^ 2) + y + 1 + y ^ 2 / H ≤ 3 * H + 2 + 1 / H := by
  have hy0 : 0 < y := by linarith
  have hH0 : 0 < H := by linarith
  -- multiply out by `H * y^2 > 0`
  have key : (H * (1 + 1 / y + 1 / y ^ 2) + y + 1 + y ^ 2 / H) * (H * y ^ 2)
      ≤ (3 * H + 2 + 1 / H) * (H * y ^ 2) := by
    have e1 : (H * (1 + 1 / y + 1 / y ^ 2) + y + 1 + y ^ 2 / H) * (H * y ^ 2)
        = H ^ 2 * y ^ 2 + H ^ 2 * y + H ^ 2 + H * y ^ 3 + H * y ^ 2 + y ^ 4 := by
      field_simp
    have e2 : (3 * H + 2 + 1 / H) * (H * y ^ 2) = 3 * H ^ 2 * y ^ 2 + 2 * H * y ^ 2 + y ^ 2 := by
      field_simp
    rw [e1, e2]
    -- difference: 2H²y² − H²y − H² + Hy² − Hy³ + y² − y⁴ ≥ 0, i.e.
    -- H²(y−1)(2y+1) − y²(y−1)(H + y + 1) ≥ 0 when y² ≤ H, y ≥ 1
    have hfac : 3 * H ^ 2 * y ^ 2 + 2 * H * y ^ 2 + y ^ 2
        - (H ^ 2 * y ^ 2 + H ^ 2 * y + H ^ 2 + H * y ^ 3 + H * y ^ 2 + y ^ 4)
        = (y - 1) * (H ^ 2 * (2 * y + 1) - y ^ 2 * (H + y + 1)) := by ring
    have h1 : 0 ≤ y - 1 := by linarith
    have h2 : 0 ≤ H ^ 2 * (2 * y + 1) - y ^ 2 * (H + y + 1) := by
      -- y² ≤ H ⇒ y²(H + y + 1) ≤ H(H + y + 1) ≤ H²(2y + 1) since H ≥ y + 1 > ... use H ≥ y² ≥ y
      have hyy : y ≤ y ^ 2 := by nlinarith
      have hHy : y ≤ H := le_trans hyy hyH
      nlinarith [mul_le_mul_of_nonneg_right hyH (by linarith : (0:ℝ) ≤ H + y + 1)]
    nlinarith [mul_nonneg h1 h2]
  have hpos : 0 < H * y ^ 2 := by positivity
  exact le_of_mul_le_mul_right key hpos

/-- The function `3 H + 2 + 1/H` is increasing for `H ≥ 1`. -/
theorem three_H_mono (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) :
    3 * H + 2 + 1 / H ≤ 3 * K + 2 + 1 / K := by
  have hK : 1 ≤ K := le_trans hH hHK
  have hH0 : 0 < H := by linarith
  have hK0 : 0 < K := by linarith
  have : 1 / H - 1 / K ≤ 3 * (K - H) := by
    rw [div_sub_div _ _ hH0.ne' hK0.ne', div_le_iff₀ (by positivity)]
    have hHK1 : (0:ℝ) ≤ H * K - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hHK) hHK1]
  linarith

end PerrinI

#print axioms PerrinI.g_le_g_one
#print axioms PerrinI.three_H_mono

namespace PerrinI

/-- Product inequality: for `y₁, y₂, y₃ ∈ [0, 1]`, `1 - y₁ y₂ y₃ ≤ (1 - y₁) + (1 - y₂) + (1 - y₃)`. -/
theorem one_sub_prod3 (a b c : ℝ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - a * b * c ≤ (1 - a) + (1 - b) + (1 - c) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1), mul_nonneg _ha0 _hb0,
    mul_nonneg (mul_nonneg _ha0 _hb0) (sub_nonneg.mpr hc1)]

/-- One factor: `1 - (1 - β) / (1 + 1/t + 1/t²) < β + 1/t` for `t ≥ 1` and `0 ≤ β ≤ 1`. -/
theorem one_factor (t β : ℝ) (ht : 1 ≤ t) (hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1) :
    1 - (1 - β) / (1 + 1 / t + 1 / t ^ 2) < β + 1 / t := by
  have ht0 : 0 < t := by linarith
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have hu2 : 1 / t ^ 2 = u ^ 2 := by rw [hu]; field_simp
  rw [hu2]
  have hD : 0 < 1 + u + u ^ 2 := by positivity
  have key : (1 - β - u) * (1 + u + u ^ 2) < 1 - β := by
    have e : 1 - β - (1 - β - u) * (1 + u + u ^ 2) = β * u + β * u ^ 2 + u ^ 3 := by ring
    have : 0 < β * u + β * u ^ 2 + u ^ 3 := by positivity
    linarith
  have := (lt_div_iff₀ hD).mpr key
  linarith

set_option maxHeartbeats 1000000 in
/-- **Astra's Lemma 5 (three inert factors), case `r < p q`.**
Real-variable form: positive reals with `d_t * i_t = t^2 + t + 1`, cofactors `m_p = q r`, `m_q = p r`, `m_r = p q`,
`m_t - b_t = a_t d_t` with `1 ≤ b_t ≤ t`, `a_t > 0`, `pq ≥ 2 d_r + 1`, and the integrality consequence
`a_p a_q a_r ≤ J - 1` where `J = i_p i_q i_r`. Then `r < J (3 i_r / 2 + 2 + 2 / i_r)`. -/
theorem triple_bound (p q r dp dq dr ip iq ir ap aq ar bp bq br : ℝ)
    (hp : 1 ≤ p) (hpq : p < q) (hqr : q < r) (hrpq : r < p * q)
    (hdp : dp * ip = p ^ 2 + p + 1) (hdq : dq * iq = q ^ 2 + q + 1) (hdr : dr * ir = r ^ 2 + r + 1)
    (hdp0 : 0 < dp) (hdq0 : 0 < dq) (hdr0 : 0 < dr) (hip0 : 0 < ip) (hiq0 : 0 < iq) (hir0 : 0 < ir)
    (hap : q * r - bp = ap * dp) (haq : p * r - bq = aq * dq) (har : p * q - br = ar * dr)
    (hap0 : 0 < ap) (haq0 : 0 < aq) (har0 : 0 < ar)
    (hbp1 : 1 ≤ bp) (hbpt : bp ≤ p) (hbq1 : 1 ≤ bq) (hbqt : bq ≤ q) (hbr1 : 1 ≤ br) (hbrt : br ≤ r)
    (hpq2 : 2 * dr + 1 ≤ p * q)
    (hint : ap * aq * ar ≤ ip * iq * ir - 1) :
    r < ip * iq * ir * (3 * ir / 2 + 2 + 2 / ir) := by
  set J := ip * iq * ir with hJ
  have hq : 1 < q := by linarith
  have hr : 1 < r := by linarith
  have hJ0 : 0 < J := by positivity
  -- the three factors y_t = (m_t - b_t) / (t^2 + t + 1) written as (1 - b_t/m_t)/(1 + 1/t + 1/t^2) * (m_t / t^2)
  have hmp : 0 < q * r := by positivity
  have hmq : 0 < p * r := by positivity
  have hmr : 0 < p * q := by positivity
  set yp := (1 - bp / (q * r)) / (1 + 1 / p + 1 / p ^ 2) with hyp
  set yq := (1 - bq / (p * r)) / (1 + 1 / q + 1 / q ^ 2) with hyq
  set yr := (1 - br / (p * q)) / (1 + 1 / r + 1 / r ^ 2) with hyr
  -- product identity: a_p a_q a_r / J = yp yq yr
  have hprod : ap * aq * ar / J = yp * yq * yr := by
    have e : ap * aq * ar / J = (q * r - bp) * (p * r - bq) * (p * q - br)
        / ((p ^ 2 + p + 1) * (q ^ 2 + q + 1) * (r ^ 2 + r + 1)) := by
      rw [hap, haq, har, ← hdp, ← hdq, ← hdr, hJ]
      field_simp
      try ring
    rw [e, hyp, hyq, hyr]
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := by linarith
    have hr0 : 0 < r := by linarith
    field_simp
    try ring
  -- bounds 0 ≤ y_t ≤ 1
  have hβp : bp / (q * r) ≤ 1 := by rw [div_le_one hmp]; nlinarith
  have hβq : bq / (p * r) ≤ 1 := by rw [div_le_one hmq]; nlinarith
  have hβr : br / (p * q) ≤ 1 := by rw [div_le_one hmr]; linarith
  have hy_bounds : ∀ (t β : ℝ), 1 ≤ t → 0 ≤ β → β ≤ 1 →
      0 ≤ (1 - β) / (1 + 1 / t + 1 / t ^ 2) ∧ (1 - β) / (1 + 1 / t + 1 / t ^ 2) ≤ 1 := by
    intro t β ht hb0 hb1
    have ht0 : 0 < t := by linarith
    have hden : 1 ≤ 1 + 1 / t + 1 / t ^ 2 := by
      have h1 : 0 < 1 / t := by positivity
      have h2 : 0 < 1 / t ^ 2 := by positivity
      linarith
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
  have hbp0 : 0 ≤ bp / (q * r) := by positivity
  have hbq0 : 0 ≤ bq / (p * r) := by positivity
  have hbr0 : 0 ≤ br / (p * q) := by positivity
  obtain ⟨hyp0, hyp1⟩ := hy_bounds p _ hp hbp0 hβp
  obtain ⟨hyq0, hyq1⟩ := hy_bounds q _ hq.le hbq0 hβq
  obtain ⟨hyr0, hyr1⟩ := hy_bounds r _ hr.le hbr0 hβr
  -- 1/J ≤ 1 - prod
  have hstep1 : 1 / J ≤ 1 - yp * yq * yr := by
    rw [← hprod]
    have e : 1 - ap * aq * ar / J = (J - ap * aq * ar) / J := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hJ0.le
  have hstep2 : 1 - yp * yq * yr ≤ (1 - yp) + (1 - yq) + (1 - yr) :=
    one_sub_prod3 _ _ _ hyp0 hyp1 hyq0 hyq1 hyr0 hyr1
  have hfp := one_factor p _ hp hbp0 hβp
  have hfq := one_factor q _ hq.le hbq0 hβq
  have hfr := one_factor r _ hr.le hbr0 hβr
  -- 1/J < sum (b_t/m_t + 1/t) ≤ sum (t/m_t + 1/t)
  have hsum : 1 / J < (p / (q * r) + 1 / p) + (q / (p * r) + 1 / q) + (r / (p * q) + 1 / r) := by
    have h1 : bp / (q * r) ≤ p / (q * r) := div_le_div_of_nonneg_right hbpt hmp.le
    have h2 : bq / (p * r) ≤ q / (p * r) := div_le_div_of_nonneg_right hbqt hmq.le
    have h3 : br / (p * q) ≤ r / (p * q) := div_le_div_of_nonneg_right hbrt hmr.le
    linarith
  -- multiply by r and rewrite through H = r^2/(pq), y = r/q
  set H := r ^ 2 / (p * q) with hH
  set y := r / q with hy
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hq0]; linarith
  have hyH : y ^ 2 ≤ H := by
    rw [hy, hH, div_pow, div_le_div_iff₀ (by positivity) hmr]
    have hpq' : p * q ≤ q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hpq.le hq0.le
    exact mul_le_mul_of_nonneg_left hpq' (sq_nonneg r)
  have hH1 : 1 < H := by
    rw [hH, lt_div_iff₀ hmr, one_mul]
    have h1 : p * q < q * q := mul_lt_mul_of_pos_right hpq hq0
    have h2 : q * q < r * r := mul_self_lt_mul_self hq0.le hqr
    rw [sq]; linarith
  have hrsum : r * ((p / (q * r) + 1 / p) + (q / (p * r) + 1 / q) + (r / (p * q) + 1 / r))
      = H * (1 + 1 / y + 1 / y ^ 2) + y + 1 + y ^ 2 / H := by
    rw [hH, hy]; field_simp; ring
  have hHir : H ≤ ir / 2 := by
    rw [hH, div_le_div_iff₀ hmr (by norm_num)]
    -- r^2 * 2 ≤ ir * (pq) since pq ≥ 2 dr + 1 and dr * ir = r^2 + r + 1
    nlinarith [mul_le_mul_of_nonneg_left hpq2 hir0.le]
  have hmain : r / J < 3 * (ir / 2) + 2 + 1 / (ir / 2) := by
    have := mul_lt_mul_of_pos_left hsum hr0
    rw [hrsum] at this
    have hg := g_le_g_one H y hH1 hy1 hyH
    have hm := three_H_mono H (ir / 2) hH1.le hHir
    calc r / J = r * (1 / J) := by ring
      _ < _ := this
      _ ≤ _ := hg
      _ ≤ _ := hm
  have : 1 / (ir / 2) = 2 / ir := by field_simp
  rw [this] at hmain
  rw [div_lt_iff₀ hJ0] at hmain
  linarith

end PerrinI

#print axioms PerrinI.triple_bound

/-! Non-vacuity: the hypotheses of `triple_bound` are satisfiable
(`p, q, r = 3, 5, 7`, `d = 13, 31, 3`, `i = 1, 1, 19`, `b = 1, 1, 1`). -/
example : (7 : ℝ) < 1 * 1 * 19 * (3 * 19 / 2 + 2 + 2 / 19) :=
  PerrinI.triple_bound 3 5 7 13 31 3 1 1 19 (34 / 13) (20 / 31) (14 / 3) 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
