module

public import PerrinGrantham.IpotesiPerrin
public import PerrinGrantham.RadiciUnita

@[expose] public section

set_option autoImplicit false

/-!
# (hyp) at fixed `d`: union over the cycle exponents `w`

The admissible `w < d` (those with `d ∣ w² + w + 1`) are cube roots of unity mod `d`, so there are at most
`r_3(d) ≤ 3 ^ ω(d)` of them for odd `d`. For each, `hyp_perrin` gives one certificate `N_w ≠ 0` with at most
`15 ⌊√d⌋ + 2` prime factors. Hence the primes `p` with order `d` and a cycle are at most `3 ^ ω(d) (15 ⌊√d⌋ + 2)`.
-/

namespace PerrinI

open Finset

/-- Admissible exponents inject into the cube roots of unity mod `d`. -/
theorem card_admissible_le (d : ℕ) [NeZero d] :
    ((range d).filter (fun w : ℕ => (d : ℤ) ∣ (w : ℤ) ^ 2 + w + 1)).card ≤ rootsCount d 3 := by
  classical
  unfold rootsCount
  apply card_le_card_of_injOn (fun w : ℕ => (w : ZMod d))
  · intro w hw
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    have h := hw.2
    have : ((w : ℤ) : ZMod d) ^ 2 + (w : ℤ) + 1 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr h
      push_cast at this ⊢; exact this
    have e : ((w : ZMod d)) ^ 3 = 1 := by
      have h3 : ((w : ZMod d)) ^ 3 - 1 = ((w : ZMod d) - 1) * (((w : ZMod d)) ^ 2 + (w : ZMod d) + 1) := by ring
      push_cast at this
      rw [this, mul_zero] at h3
      exact sub_eq_zero.mp h3
    exact e
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b d).mp hab
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this

/-- **(hyp) at fixed `d`, Perrin.** Let `S` be a finite set of primes, each with an admissible exponent
`wf p < d` and a field of characteristic `p` where the three distinct roots of `T³ - T - 1` have order dividing `d`
and are cycled by `t ↦ t ^ wf p`. Then `#S ≤ r_3(d) · (15 ⌊√d⌋ + 2)`. -/
theorem hyp_perrin_d (d : ℕ) [NeZero d] (S : Finset ℕ) (wf : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ wf p < d ∧ (d : ℤ) ∣ (wf p : ℤ) ^ 2 + wf p + 1 ∧
      ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K),
        x ^ 3 = x + 1 ∧ y ^ 3 = y + 1 ∧ z ^ 3 = z + 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        x ^ wf p = y ∧ y ^ wf p = z ∧ z ^ wf p = x ∧ x ^ d = 1 ∧ y ^ d = 1 ∧ z ^ d = 1) :
    S.card ≤ rootsCount d 3 * (15 * Nat.sqrt d + 2) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set W := (range d).filter (fun w : ℕ => (d : ℤ) ∣ (w : ℤ) ^ 2 + w + 1) with hW
  -- choose a certificate for each admissible w
  have hcert : ∀ w ∈ W, ∃ N : ℤ, N ≠ 0 ∧ N.natAbs.primeFactors.card ≤ 15 * Nat.sqrt d + 2 ∧
      ∀ (p : ℕ) (K : Type) [Field K] [CharP K p] (x y z : K),
        x ^ 3 = x + 1 → y ^ 3 = y + 1 → z ^ 3 = z + 1 → x ≠ y → x ≠ z → y ≠ z →
        x ^ w = y → y ^ w = z → z ^ w = x → x ^ d = 1 → y ^ d = 1 → z ^ d = 1 → (p : ℤ) ∣ N := by
    intro w hw
    simp only [hW, mem_filter] at hw
    exact hyp_perrin d w hd hw.2
  choose! Nf hNf0 hNfc hNfd using hcert
  calc S.card ≤ (W.biUnion (fun w => (Nf w).natAbs.primeFactors)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hpr, hwd, hwdiv, K, iF, iC, x, y, z, hx, hy, hz, hxy, hxz, hyz, hcx, hcy, hcz, hdx, hdy, hdz⟩ := hS p hp
        have hwW : wf p ∈ W := by simp only [hW, mem_filter, mem_range]; exact ⟨hwd, hwdiv⟩
        rw [mem_biUnion]
        refine ⟨wf p, hwW, ?_⟩
        have hdvd := hNfd (wf p) hwW p K x y z hx hy hz hxy hxz hyz hcx hcy hcz hdx hdy hdz
        rw [Nat.mem_primeFactors]
        refine ⟨hpr, ?_, by simpa using hNf0 (wf p) hwW⟩
        exact Int.natCast_dvd.mp hdvd
    _ ≤ ∑ w ∈ W, (Nf w).natAbs.primeFactors.card := card_biUnion_le
    _ ≤ ∑ _w ∈ W, (15 * Nat.sqrt d + 2) := sum_le_sum (fun w hw => hNfc w hw)
    _ = W.card * (15 * Nat.sqrt d + 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ rootsCount d 3 * (15 * Nat.sqrt d + 2) := Nat.mul_le_mul_right _ (card_admissible_le d)

end PerrinI

#print axioms PerrinI.hyp_perrin_d
