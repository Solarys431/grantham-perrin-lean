module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Astra's maximal-divisor step for Lemma «euler»

For a prime `p` and its order `d_p`, let `b_p` be the largest divisor of `d_p` that is `≤ p`.
If `b_p < d_p`, some prime `ℓ ∣ d_p / b_p` gives a divisor `b_p ℓ ∣ d_p` with `p < b_p ℓ`.
Hence, for fixed `b`, the primes with `b_p = b < d_p` and `d_p ∣ D` lie in the union over the primes `ℓ ∣ D`
of the sets `{x < b ℓ : x ^ h ≡ 1 (mod b ℓ)}`.
-/

namespace PerrinI

open Finset

/-- The jump: a prime `ℓ` with `b ℓ ∣ d` and `p < b ℓ`. -/
theorem exists_prime_jump (d p b : ℕ) (hd : 0 < d) (hb : b ∣ d) (hmax : ∀ e, e ∣ d → e ≤ p → e ≤ b)
    (hlt : b < d) : ∃ ℓ, ℓ.Prime ∧ b * ℓ ∣ d ∧ p < b * ℓ := by
  obtain ⟨k, hk⟩ := hb
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, zero_mul] at hk; omega
    · exact h
  have hk1 : k ≠ 1 := by intro h; rw [h, mul_one] at hk; omega
  obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd hk1
  refine ⟨ℓ, hℓ, ?_, ?_⟩
  · rw [hk]; exact Nat.mul_dvd_mul_left b hℓk
  · by_contra hle
    rw [not_lt] at hle
    have hdiv : b * ℓ ∣ d := by rw [hk]; exact Nat.mul_dvd_mul_left b hℓk
    have := hmax (b * ℓ) hdiv hle
    have h2 := hℓ.two_le
    nlinarith

/-- **Counting the primes with `b_p = b < d_p`.** Data: a finite set `S`, orders `dfun`, chosen divisors `bfun`.
Hypotheses: `dfun p ∣ D`, `p ^ h ≡ 1 (mod dfun p)`, `bfun p` is the largest divisor of `dfun p` not exceeding `p`.
Then at most `∑_{ℓ ∣ D prime} #{x < b ℓ : x ^ h ≡ 1 (mod b ℓ)}` elements of `S` have `bfun p = b < dfun p`. -/
theorem card_jump_le (S : Finset ℕ) (D h b : ℕ) (hD : 0 < D) (dfun bfun : ℕ → ℕ)
    (hdD : ∀ p ∈ S, dfun p ∣ D) (hroot : ∀ p ∈ S, ((p : ZMod (dfun p)) ^ h = 1))
    (hbd : ∀ p ∈ S, bfun p ∣ dfun p) (hmax : ∀ p ∈ S, ∀ e, e ∣ dfun p → e ≤ p → e ≤ bfun p) :
    (S.filter (fun p => bfun p = b ∧ b < dfun p)).card ≤
      ∑ ℓ ∈ D.primeFactors, ((range (b * ℓ)).filter (fun x : ℕ => ((x : ZMod (b * ℓ)) ^ h = 1))).card := by
  classical
  calc (S.filter (fun p => bfun p = b ∧ b < dfun p)).card
      ≤ (D.primeFactors.biUnion (fun ℓ => (range (b * ℓ)).filter (fun x : ℕ => ((x : ZMod (b * ℓ)) ^ h = 1)))).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter] at hp
        obtain ⟨hpS, hbe, hlt⟩ := hp
        have hd0 : 0 < dfun p := Nat.pos_of_dvd_of_pos (hdD p hpS) hD |> fun h => by
          rcases Nat.eq_zero_or_pos (dfun p) with h0 | h0
          · exfalso; have := hdD p hpS; rw [h0] at this; exact absurd (Nat.eq_zero_of_zero_dvd this) hD.ne'
          · exact h0
        obtain ⟨ℓ, hℓ, hdiv, hpl⟩ := exists_prime_jump (dfun p) p (bfun p) hd0 (hbd p hpS) (hmax p hpS)
          (by rw [hbe]; exact hlt)
        rw [hbe] at hdiv hpl
        simp only [mem_biUnion, mem_filter, mem_range]
        refine ⟨ℓ, ?_, hpl, ?_⟩
        · rw [Nat.mem_primeFactors]
          exact ⟨hℓ, Nat.dvd_trans (Nat.dvd_trans (Dvd.intro_left b rfl) hdiv) (hdD p hpS), hD.ne'⟩
        · -- reduce the root equation modulo the divisor b ℓ of dfun p
          have h1 := hroot p hpS
          have := congrArg (ZMod.castHom hdiv (ZMod (b * ℓ))) h1
          rwa [map_pow, map_natCast, map_one] at this
    _ ≤ ∑ ℓ ∈ D.primeFactors, ((range (b * ℓ)).filter (fun x : ℕ => ((x : ZMod (b * ℓ)) ^ h = 1))).card :=
        card_biUnion_le

end PerrinI

#print axioms PerrinI.exists_prime_jump
#print axioms PerrinI.card_jump_le
