module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Astra's index transformation

From a short vector `(b, c) ≠ (0, 0)` with `|b|, |c| ≤ s` and `d ∣ b + c w`, where `d ∣ w² + w + 1`,
produce natural numbers `A ≠ B`, both `≤ 3 s`, with `d ∣ A - B w`.
-/

namespace PerrinI

/-- Core with `b ≥ 0`. -/
theorem indices_of_short_nonneg (d w b c s : ℤ) (hcyc : d ∣ w ^ 2 + w + 1) (hbc : d ∣ b + c * w)
    (hb0 : 0 ≤ b) (hbs : b ≤ s) (hcs : |c| ≤ s) (hne : b ≠ 0 ∨ c ≠ 0) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ A ≤ 3 * s ∧ B ≤ 3 * s ∧ A ≠ B ∧ d ∣ A - B * w := by
  have hc := abs_le.mp hcs
  -- first produce (A0, B0) with A0 - B0 w divisible, 0 < A0 or B0 > 0, A0, B0 ≤ s
  obtain ⟨A0, B0, hA0, hB0, hA0s, hB0s, hpos, hdiv⟩ :
      ∃ A0 B0 : ℤ, 0 ≤ A0 ∧ 0 ≤ B0 ∧ A0 ≤ s ∧ B0 ≤ s ∧ (0 < A0 ∨ 0 < B0) ∧ d ∣ A0 - B0 * w := by
    rcases le_or_gt c 0 with hc0 | hc0
    · refine ⟨b, -c, hb0, by linarith, hbs, by linarith, ?_, ?_⟩
      · rcases hne with h | h
        · left; exact lt_of_le_of_ne hb0 (Ne.symm h)
        · right; exact neg_pos.mpr (lt_of_le_of_ne hc0 h)
      · have : b - -c * w = b + c * w := by ring
        rw [this]; exact hbc
    · rcases le_or_gt c b with hcb | hcb
      · refine ⟨c, b - c, hc0.le, by linarith, by linarith, by linarith, Or.inl hc0, ?_⟩
        have : c - (b - c) * w = -w * (b + c * w) + c * (w ^ 2 + w + 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hbc _) (dvd_mul_of_dvd_right hcyc _)
      · refine ⟨c - b, b, by linarith, hb0, by linarith, hbs, Or.inl (by linarith), ?_⟩
        have : c - b - b * w = w ^ 2 * (b + c * w) - (c * (w - 1) + b) * (w ^ 2 + w + 1) := by ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hbc _) (dvd_mul_of_dvd_right hcyc _)
  by_cases hAB : A0 = B0
  · -- then d ∣ 3 A0, and (3 A0, 0) works
    subst hAB
    have h3 : d ∣ 3 * A0 := by
      have e : 3 * A0 = A0 * (w ^ 2 + w + 1) + (A0 - A0 * w) * (w + 2) := by ring
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right hcyc _) (dvd_mul_of_dvd_left hdiv _)
    have hApos : 0 < A0 := by rcases hpos with h | h <;> exact h
    refine ⟨3 * A0, 0, by linarith, le_refl 0, by linarith, by linarith, by linarith, ?_⟩
    simpa using h3
  · exact ⟨A0, B0, hA0, hB0, by linarith, by linarith, hAB, hdiv⟩

/-- General case: any sign of `b`. -/
theorem indices_of_short (d w b c s : ℤ) (hcyc : d ∣ w ^ 2 + w + 1) (hbc : d ∣ b + c * w)
    (hbs : |b| ≤ s) (hcs : |c| ≤ s) (hne : b ≠ 0 ∨ c ≠ 0) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ A ≤ 3 * s ∧ B ≤ 3 * s ∧ A ≠ B ∧ d ∣ A - B * w := by
  rcases le_or_gt 0 b with hb | hb
  · exact indices_of_short_nonneg d w b c s hcyc hbc hb (le_trans (le_abs_self b) hbs) hcs hne
  · apply indices_of_short_nonneg d w (-b) (-c) s hcyc
    · have : -b + -c * w = -(b + c * w) := by ring
      rw [this]; exact dvd_neg.mpr hbc
    · linarith
    · have := abs_le.mp hbs; linarith
    · rwa [abs_neg]
    · rcases hne with h | h
      · left; exact neg_ne_zero.mpr h
      · right; exact neg_ne_zero.mpr h

end PerrinI

#print axioms PerrinI.indices_of_short
