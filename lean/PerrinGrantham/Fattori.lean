module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Elementary lemmas for the Perrin signature I

Local condition at an inert prime `p` of a squarefree `n = p * m` with signature I (Adams 1987):
`n ≡ p` or `n ≡ p ^ 2 (mod d)`, where `d` is the order of a root of `x^3 - x - 1` modulo `p`,
an odd divisor of `p ^ 2 + p + 1`, hence coprime to `p`.
-/

namespace PerrinI

/-- Cancelling `p`: the cofactor `m` is `1` or `p` modulo `d`. -/
theorem cofactor_mod (d p m : ℤ) (hcop : IsCoprime p d)
    (hj : d ∣ m * p - p ∨ d ∣ m * p - p ^ 2) :
    d ∣ m - 1 ∨ d ∣ m - p := by
  rcases hj with h | h
  · left
    have h' : d ∣ p * (m - 1) := by
      have : p * (m - 1) = m * p - p := by ring
      rw [this]; exact h
    exact hcop.symm.dvd_of_dvd_mul_left h'
  · right
    have h' : d ∣ p * (m - p) := by
      have : p * (m - p) = m * p - p ^ 2 := by ring
      rw [this]; exact h
    exact hcop.symm.dvd_of_dvd_mul_left h'

/-- With `d` odd and `m, p` odd, the divisibility improves to `2 * d`. -/
theorem cofactor_mod_two (d p m : ℤ) (hd : Odd d) (hp : Odd p) (hm : Odd m)
    (hcop : IsCoprime p d) (hj : d ∣ m * p - p ∨ d ∣ m * p - p ^ 2) :
    2 * d ∣ m - 1 ∨ 2 * d ∣ m - p := by
  have h2d : IsCoprime (2 : ℤ) d := by
    rcases hd with ⟨k, rfl⟩
    exact ⟨-k, 1, by ring⟩
  rcases cofactor_mod d p m hcop hj with h | h
  · left
    have hev : (2 : ℤ) ∣ m - 1 := by
      rcases hm with ⟨k, rfl⟩; exact ⟨k, by ring⟩
    exact IsCoprime.mul_dvd h2d hev h
  · right
    have hev : (2 : ℤ) ∣ m - p := by
      rcases hm with ⟨k, rfl⟩; rcases hp with ⟨l, rfl⟩; exact ⟨k - l, by ring⟩
    exact IsCoprime.mul_dvd h2d hev h

/-- Size consequence: if `m ≠ 1` and `m ≠ p`, then `2 * d ≤ |m - 1|` or `2 * d ≤ |m - p|`. -/
theorem order_small (d p m : ℤ) (hd : Odd d) (hp : Odd p) (hm : Odd m)
    (hcop : IsCoprime p d) (hj : d ∣ m * p - p ∨ d ∣ m * p - p ^ 2)
    (hm1 : m ≠ 1) (hmp : m ≠ p) :
    2 * d ≤ |m - 1| ∨ 2 * d ≤ |m - p| := by
  rcases cofactor_mod_two d p m hd hp hm hcop hj with h | h
  · left
    exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hm1)) ((dvd_abs _ _).mpr h)
  · right
    exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hmp)) ((dvd_abs _ _).mpr h)

/-- The large-prime case: if `m < p` (that is, `p > √n`), then `2 * d < p`: the order is anomalous. -/
theorem large_factor_anomalous (d p m : ℤ) (_hdpos : 0 < d) (hd : Odd d) (hp : Odd p) (hm : Odd m)
    (hm1 : 1 < m) (hmp : m < p)
    (hcop : IsCoprime p d) (hj : d ∣ m * p - p ∨ d ∣ m * p - p ^ 2) :
    2 * d < p := by
  rcases order_small d p m hd hp hm hcop hj (by omega) (by omega) with h | h
  · rw [abs_of_pos (by omega)] at h; omega
  · rw [abs_of_neg (by omega)] at h; omega

/-- The small-prime case: if `p < m` (that is, `p < √n`) and `d * i = p^2 + p + 1`,
then `2 p (p^2 + p + 1) < i * n` with `n = p * m`: `p` lies below the cube root of `i n / 2`. -/
theorem small_factor_cube_root (d p m i : ℤ) (hdpos : 0 < d) (hd : Odd d) (hp : Odd p) (hm : Odd m)
    (hp1 : 0 < p) (hpm : p < m) (hindex : d * i = p ^ 2 + p + 1)
    (hcop : IsCoprime p d) (hj : d ∣ m * p - p ∨ d ∣ m * p - p ^ 2) :
    2 * p * (p ^ 2 + p + 1) < i * (p * m) := by
  have hlt : 2 * d < m := by
    rcases order_small d p m hd hp hm hcop hj (by omega) (by omega) with h | h
    · rw [abs_of_pos (by omega)] at h; omega
    · rw [abs_of_pos (by omega)] at h; omega
  have : 2 * d * i < m * i := by nlinarith
  calc 2 * p * (p ^ 2 + p + 1) = p * (2 * d * i) := by rw [← hindex]; ring
    _ < p * (m * i) := by nlinarith
    _ = i * (p * m) := by ring

/-- Two factors: if `n = p * q` with `p < q`, `q` inert with odd order `d`, and the cyclic condition holds at `q`,
then `2 * d < q`. Hence two inert factors are impossible unless the order at the larger one is anomalous. -/
theorem two_factors_need_anomalous (d p q : ℤ) (hdpos : 0 < d) (hd : Odd d) (hp : Odd p) (hq : Odd q)
    (hp1 : 1 < p) (hpq : p < q) (hcop : IsCoprime q d)
    (hj : d ∣ p * q - q ∨ d ∣ p * q - q ^ 2) :
    2 * d < q :=
  large_factor_anomalous d q p hdpos hd hq hp hp1 hpq hcop hj

/-- Short vector (pigeonhole): for `d ≥ 1` and any `w`, there are `(b, c) ≠ (0, 0)` with
`|b|, |c| ≤ ⌊√d⌋` and `d ∣ b + c * w`. -/
theorem short_vector (d : ℕ) (hd : 0 < d) (w : ℤ) :
    ∃ b c : ℤ, (b ≠ 0 ∨ c ≠ 0) ∧ |b| ≤ Nat.sqrt d ∧ |c| ≤ Nat.sqrt d ∧ (d : ℤ) ∣ b + c * w := by
  set s := Nat.sqrt d with hs
  let S : Finset (ℕ × ℕ) := Finset.range (s + 1) ×ˢ Finset.range (s + 1)
  let f : ℕ × ℕ → ℤ := fun x => ((x.1 : ℤ) + (x.2 : ℤ) * w) % (d : ℤ)
  let T : Finset ℤ := Finset.Ico 0 (d : ℤ)
  have hmaps : ∀ x ∈ S, f x ∈ T := by
    intro x _
    simp only [T, Finset.mem_Ico, f]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast hd.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hd)⟩
  have hcard : T.card < S.card := by
    simp only [T, S, Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_product, Finset.card_range]
    have := Nat.lt_succ_sqrt d
    rw [← hs] at this
    nlinarith [this]
  obtain ⟨x, hx, y, hy, hne, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [S, Finset.mem_product, Finset.mem_range] at hx hy
  refine ⟨(x.1 : ℤ) - y.1, (x.2 : ℤ) - y.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    simp only [not_or, not_not] at h
    apply hne
    have h1 : x.1 = y.1 := by have := h.1; omega
    have h2 : x.2 = y.2 := by have := h.2; omega
    exact Prod.ext h1 h2
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega
  · have hm : Int.ModEq (d : ℤ) ((y.1 : ℤ) + y.2 * w) ((x.1 : ℤ) + x.2 * w) := hfeq.symm
    have h' : ((x.1 : ℤ) - y.1) + ((x.2 : ℤ) - y.2) * w = ((x.1 : ℤ) + x.2 * w) - (y.1 + y.2 * w) := by ring
    rw [h']
    exact Int.ModEq.dvd hm

end PerrinI

/-! Sanity checks: the hypotheses are satisfiable (Astra's example `87 = 3 * 29` for `β = α^67`, where the order
of `β` is `13` at both primes; the lemma is not vacuous). -/
example : 2 * (13 : ℤ) < 29 :=
  PerrinI.large_factor_anomalous 13 29 3 (by norm_num) ⟨6, by norm_num⟩ ⟨14, by norm_num⟩ ⟨1, by norm_num⟩
    (by norm_num) (by norm_num) (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl) (Or.inr ⟨-58, by norm_num⟩)

#print axioms PerrinI.cofactor_mod
#print axioms PerrinI.cofactor_mod_two
#print axioms PerrinI.order_small
#print axioms PerrinI.large_factor_anomalous
#print axioms PerrinI.small_factor_cube_root
#print axioms PerrinI.two_factors_need_anomalous
#print axioms PerrinI.short_vector
