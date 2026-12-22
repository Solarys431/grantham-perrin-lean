module

public import PerrinGrantham.Fattori
public import PerrinGrantham.Indici
public import PerrinGrantham.Perrin

@[expose] public section

set_option autoImplicit false

/-!
# Hypothesis (hyp) of the counting lemma for the Perrin signature I, fully elementary

For a fixed order `d` and cycle exponent `w` with `d ∣ w² + w + 1`, there is ONE nonzero integer `N`, with at most
`15 ⌊√d⌋ + 2` distinct prime factors, divisible by every prime `p` at which the three roots of `T³ - T - 1`
(distinct, of order dividing `d`, in any field of characteristic `p`) are cycled by `t ↦ t ^ w`.
Hence at most `15 ⌊√d⌋ + 2` such primes for each `(d, w)`: this is (hyp) with `a = 3/2`.
Ingredients: short vector, Astra's index transformation, Astra's Perrin-sequence certificate.
-/

namespace PerrinI

theorem hyp_perrin (d w : ℕ) (hd : 0 < d) (hcyc : (d : ℤ) ∣ (w : ℤ) ^ 2 + w + 1) :
    ∃ N : ℤ, N ≠ 0 ∧ N.natAbs.primeFactors.card ≤ 15 * Nat.sqrt d + 2 ∧
      ∀ (p : ℕ) (K : Type) [Field K] [CharP K p] (x y z : K),
        x ^ 3 = x + 1 → y ^ 3 = y + 1 → z ^ 3 = z + 1 → x ≠ y → x ≠ z → y ≠ z →
        x ^ w = y → y ^ w = z → z ^ w = x → x ^ d = 1 → y ^ d = 1 → z ^ d = 1 →
        (p : ℤ) ∣ N := by
  obtain ⟨b, c, hne, hb, hc, hdiv⟩ := short_vector d hd (w : ℤ)
  obtain ⟨A, B, hA0, hB0, hA, hB, hAB, hABd⟩ :=
    indices_of_short (d : ℤ) (w : ℤ) b c (Nat.sqrt d : ℤ) hcyc hdiv hb hc hne
  set A' := A.toNat with hA'
  set B' := B.toNat with hB'
  have hAc : (A' : ℤ) = A := Int.toNat_of_nonneg hA0
  have hBc : (B' : ℤ) = B := Int.toNat_of_nonneg hB0
  have hA'B' : A' ≠ B' := by
    intro h; apply hAB; rw [← hAc, ← hBc, h]
  have hA's : A' ≤ 3 * Nat.sqrt d := by have := hA; rw [← hAc] at this; exact_mod_cast this
  have hB's : B' ≤ 3 * Nat.sqrt d := by have := hB; rw [← hBc] at this; exact_mod_cast this
  obtain ⟨hN0, hcard⟩ := primes_dividing_difference hA'B' hA's hB's
  refine ⟨(P (5 * A') : ℤ) - P (5 * B'), ?_, ?_, ?_⟩
  · intro h; apply hN0; simp [h]
  · calc _ ≤ 5 * (3 * Nat.sqrt d) + 2 := hcard
      _ = 15 * Nat.sqrt d + 2 := by ring
  · intro p K _ _ x y z hx hy hz hxy hxz hyz hcx hcy hcz hdx hdy hdz
    have hmod : A' ≡ B' * w [MOD d] := by
      rw [Nat.modEq_iff_dvd]
      have : ((B' * w : ℕ) : ℤ) - (A' : ℤ) = -((A : ℤ) - B * w) := by push_cast; rw [hAc, hBc]; ring
      rw [this]; exact dvd_neg.mpr hABd
    exact perrin_cycle_dvd p x y z hx hy hz hxy hxz hyz w d A' B' hcx hcy hcz hdx hdy hdz hmod

end PerrinI

#print axioms PerrinI.hyp_perrin
