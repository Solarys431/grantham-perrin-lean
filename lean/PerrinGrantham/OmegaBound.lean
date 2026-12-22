module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Explicit bound on the number of prime factors: `ω(b) ≤ 2 log Y / log log Y` for `b ≤ Y`, `log log Y ≥ 6`

Needed for the uniform constant `W ≥ C ^ ω(D)` of the master lemma (`D ≤ X^h`).
Proof: `ω(b)! ≤ ∏_{p ∣ b} p ≤ b`, then `k^k / k! ≤ e^k`.
-/

namespace PerrinI.Rankin

open Finset Real

theorem prod_ge_factorial (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x) : S.card.factorial ≤ ∏ x ∈ S, x := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [card_insert_of_notMem ha, prod_insert ha, Nat.factorial_succ]
    have ih' := ih (fun x hx => hS x (mem_insert_of_mem hx))
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Ico 1 a := by
        intro x hx
        rw [mem_Ico]
        exact ⟨hS x (mem_insert_of_mem hx), hlt x hx⟩
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      have ha0 : 0 < a := hS a (mem_insert_self a s)
      omega
    exact Nat.mul_le_mul hcard ih'

theorem omega_factorial_le (b : ℕ) (hb : 0 < b) : b.primeFactors.card.factorial ≤ b :=
  (prod_ge_factorial _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)).trans
    (Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b))

theorem omega_le_log (b : ℕ) (Y : ℝ) (hb : 0 < b) (hbY : (b : ℝ) ≤ Y) (hl : 6 ≤ Real.log (Real.log Y)) :
    (b.primeFactors.card : ℝ) ≤ 2 * Real.log Y / Real.log (Real.log Y) := by
  set k := b.primeFactors.card with hk
  set ℓ := Real.log Y with hℓ
  set lam := Real.log ℓ with hlam
  have hlam0 : 0 < lam := by linarith
  have hY1 : 1 ≤ Y := le_trans (by exact_mod_cast hb) hbY
  have hℓnn : 0 ≤ ℓ := Real.log_nonneg hY1
  have hℓ1 : 1 < ℓ := by
    by_contra h
    push Not at h
    have : Real.log ℓ ≤ 0 := Real.log_nonpos hℓnn h
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  set t0 := 2 * ℓ / lam with ht0
  have ht0pos : 0 < t0 := by positivity
  by_contra hcon
  push Not at hcon
  -- hcon : t0 < k
  have hk0 : (0 : ℝ) < k := lt_trans ht0pos hcon
  -- k (log k - 1) ≤ ℓ
  have hfact : (k.factorial : ℝ) ≤ Y := (by exact_mod_cast omega_factorial_le b hb : (k.factorial : ℝ) ≤ b).trans hbY
  have hexp := Real.pow_div_factorial_le_exp (k : ℝ) (le_of_lt hk0) k
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hY0 : 0 < Y := lt_of_lt_of_le hfpos hfact
  have h1 : (k : ℝ) ^ k ≤ Real.exp k * Y := by
    rw [div_le_iff₀ hfpos] at hexp
    calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := hexp
      _ ≤ Real.exp k * Y := by gcongr
  have h2 : (k : ℝ) * Real.log k ≤ k + ℓ := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hY0.ne', Real.log_exp] at this
    exact this
  -- log lam ≤ lam/4 + 2 log 2 - 1
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hloglam : Real.log lam ≤ lam / 4 + 2 * Real.log 2 - 1 := by
    have e : Real.log lam = Real.log (lam / 4) + Real.log 4 := by
      rw [Real.log_div hlam0.ne' (by norm_num)]; ring
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos (show 0 < lam / 4 by positivity)
    linarith
  have hlogt0 : Real.log t0 = Real.log 2 + lam - Real.log lam := by
    rw [ht0, Real.log_div (by positivity) hlam0.ne', Real.log_mul (by norm_num) hℓ0.ne']
  have hlt : Real.log t0 < Real.log k := Real.log_lt_log ht0pos hcon
  have hpos1 : 0 ≤ Real.log t0 - 1 := by rw [hlogt0]; nlinarith
  have h3 : t0 * (Real.log t0 - 1) ≥ ℓ := by
    rw [hlogt0, ht0]
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hlam0]
    nlinarith
  have h4 : (k : ℝ) * (Real.log k - 1) > t0 * (Real.log t0 - 1) := by
    calc (k : ℝ) * (Real.log k - 1) > k * (Real.log t0 - 1) := by
          apply mul_lt_mul_of_pos_left _ hk0; linarith
      _ ≥ t0 * (Real.log t0 - 1) := by
          apply mul_le_mul_of_nonneg_right hcon.le hpos1
  nlinarith

/-- The uniform constant `W`: for `X > 1`, `log log X ≥ 6` and `D ≤ X^h`,
`C ^ ω(D) ≤ exp(2 h log C · log X / log log X)`. -/
theorem omega_pow_bound (C h D : ℕ) (X : ℝ) (hC : 1 ≤ C) (hh : 1 ≤ h) (hX : 1 < X)
    (hv : 6 ≤ Real.log (Real.log X)) (hD : 0 < D) (hDX : (D : ℝ) ≤ X ^ h) :
    (C : ℝ) ^ D.primeFactors.card ≤
      Real.exp (2 * h * Real.log C * Real.log X / Real.log (Real.log X)) := by
  set H := Real.log X with hH
  set v := Real.log H with hvdef
  have hH0 : 0 < H := Real.log_pos hX
  have hv0 : 0 < v := by linarith
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hlogY : Real.log (X ^ h) = h * H := by rw [Real.log_pow]
  have hloglogY : Real.log (Real.log (X ^ h)) = Real.log h + v := by
    rw [hlogY, Real.log_mul (by positivity) hH0.ne']
  have hlh : 0 ≤ Real.log h := Real.log_nonneg hhr
  have hom := omega_le_log D (X ^ h) hD hDX (by rw [hloglogY]; linarith)
  rw [hlogY] at hom
  have hll : Real.log (h * H) = Real.log h + v := by rw [← hlogY]; exact hloglogY
  rw [hll] at hom
  have hom' : (D.primeFactors.card : ℝ) ≤ 2 * h * H / v := by
    calc (D.primeFactors.card : ℝ) ≤ 2 * (h * H) / (Real.log h + v) := hom
      _ ≤ 2 * (h * H) / v := div_le_div_of_nonneg_left (by positivity) hv0 (by linarith)
      _ = 2 * h * H / v := by ring
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast hC)
  calc (C : ℝ) ^ D.primeFactors.card = Real.exp (D.primeFactors.card * Real.log C) := by
        rw [Real.exp_nat_mul, Real.exp_log hC0]
    _ ≤ Real.exp (2 * h * H / v * Real.log C) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hom' hlogC
    _ = Real.exp (2 * h * Real.log C * H / v) := by ring_nf

end PerrinI.Rankin

#print axioms PerrinI.Rankin.prod_ge_factorial
#print axioms PerrinI.Rankin.omega_factorial_le
#print axioms PerrinI.Rankin.omega_le_log
#print axioms PerrinI.Rankin.omega_pow_bound
