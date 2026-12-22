module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Astra's shortcut: the short vector is never on the line `c = 2 b`

If `d ∣ w^2 + w + 1` (the cycle condition) and `d ∣ b + c w` with `c^2 ≤ d` and `(b, c) ≠ (0, 0)`, then `c ≠ 2 b`.
Consequence (with `ρ > 1` the real root of `x^3 - x - 1` and `|β| = ρ^{-1/2}` for the complex roots):
`|ρ^b β^c|^2 = ρ^{2b - c} ≠ 1`, hence `ρ^b β^c ≠ 1` without any Galois theory.
-/

namespace PerrinI

theorem short_vector_not_double (d : ℤ) (_hd : 0 < d) (w b c : ℤ)
    (hcyc : d ∣ w ^ 2 + w + 1) (hshort : d ∣ b + c * w) (hc : c ^ 2 ≤ d)
    (hne : b ≠ 0 ∨ c ≠ 0) : c ≠ 2 * b := by
  intro hc2
  have hb : b ≠ 0 := by
    rcases hne with h | h
    · exact h
    · intro hb0; apply h; rw [hc2, hb0]; ring
  -- d ∣ b (1 + 2 w)
  have h1 : d ∣ b * (1 + 2 * w) := by
    have : b * (1 + 2 * w) = b + c * w := by rw [hc2]; ring
    rw [this]; exact hshort
  -- d ∣ 3 b^2 via 4 b^2 (w^2 + w + 1) - (b (1 + 2 w))^2 = 3 b^2
  have h3 : d ∣ 3 * b ^ 2 := by
    have e : 3 * b ^ 2 = 4 * b ^ 2 * (w ^ 2 + w + 1) - (b * (1 + 2 * w)) * (b * (1 + 2 * w)) := by ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hcyc _) (dvd_mul_of_dvd_left h1 _)
  -- 0 < 3 b^2 < d
  have hpos : 0 < 3 * b ^ 2 := by positivity
  have hlt : 3 * b ^ 2 < d := by
    have : 4 * b ^ 2 ≤ d := by rw [hc2] at hc; nlinarith
    nlinarith [sq_nonneg b]
  have := Int.le_of_dvd hpos h3
  omega

/-- The modulus consequence: for `ρ > 1` and `|β|^2 = ρ⁻¹`, if `c ≠ 2 b` then `‖ρ^b β^c‖ ≠ 1`, so `ρ^b β^c ≠ 1`. -/
theorem rho_beta_ne_one (ρ : ℝ) (hρ : 1 < ρ) (β : ℂ) (hβ : ‖β‖ ^ 2 = ρ⁻¹) (b c : ℤ) (hbc : c ≠ 2 * b) :
    (ρ : ℂ) ^ b * β ^ c ≠ 1 := by
  intro h
  have hρ0 : 0 < ρ := by linarith
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hβ; simp at hβ; linarith
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  simp only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0, norm_one, one_pow,
    mul_pow] at hn
  -- ‖β‖^c squared = (‖β‖^2)^c = ρ^(-c)
  have hβc : (‖β‖ ^ c) ^ 2 = ρ ^ (-c) := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hβ, inv_zpow']
  have hρb : (ρ ^ b) ^ 2 = ρ ^ (2 * b) := by
    rw [← zpow_natCast, ← zpow_mul]; ring_nf
  rw [hβc, hρb, ← zpow_add₀ hρ0.ne'] at hn
  have hexp : 2 * b + -c ≠ 0 := by omega
  have := (zpow_right_injective₀ hρ0 (ne_of_gt hρ)) (show ρ ^ (2 * b + -c) = ρ ^ (0 : ℤ) by rw [hn, zpow_zero])
  exact hexp this

end PerrinI

#print axioms PerrinI.short_vector_not_double
#print axioms PerrinI.rho_beta_ne_one
