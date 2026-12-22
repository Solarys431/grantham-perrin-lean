module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Astra's second shortcut: the Perrin sequence certifies the prime count by itself

`P 0 = 3, P 1 = 0, P 2 = 2, P (n + 3) = P (n + 1) + P n`.
Facts used: `P (n + 5) = P n + P (n + 1) + P (n + 2)`, so `n ↦ P (5 n)` is strictly increasing,
and `P n ≤ 3 * 2 ^ n`. Hence two distinct indices give a nonzero difference `P (5 A) - P (5 B)`
of size at most `3 * 2 ^ (5 max(A,B))`.
-/

namespace PerrinI

/-- The Perrin sequence. -/
def P : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => P (n + 1) + P n

/-- Negative-index Perrin sequence: Q k is A(-k), valued in the integers. -/
def Q : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => Q k - Q (k + 2)

theorem P_succ3 (n : ℕ) : P (n + 3) = P (n + 1) + P n := rfl

theorem P_add5 (n : ℕ) : P (n + 5) = P n + P (n + 1) + P (n + 2) := by
  have h5 : P (n + 5) = P (n + 3) + P (n + 2) := P_succ3 (n + 2)
  have h4 : P (n + 4) = P (n + 2) + P (n + 1) := P_succ3 (n + 1)
  rw [h5, P_succ3 n]
  ring

/-- `P (n + 1) + P (n + 2) > 0` for all `n`. -/
theorem P_pos_pair (n : ℕ) : 0 < P (n + 1) + P (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      -- P (k+4) + P (k+5) = (P (k+2) + P (k+1)) + (P (k+3) + P (k+2)) ≥ P (k+1) + P (k+2) > 0
      have h := ih k (by omega)
      have e4 : P (k + 3 + 1) = P (k + 2) + P (k + 1) := P_succ3 (k + 1)
      have e5 : P (k + 3 + 2) = P (k + 3) + P (k + 2) := P_succ3 (k + 2)
      rw [e4, e5]
      omega

theorem P_lt_P_add5 (n : ℕ) : P n < P (n + 5) := by
  rw [P_add5]
  have := P_pos_pair n
  omega

/-- `n ↦ P (5 n)` is strictly increasing. -/
theorem P5_strictMono : StrictMono (fun n => P (5 * n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  show P (5 * n) < P (5 * (n + 1))
  have : 5 * (n + 1) = 5 * n + 5 := by ring
  rw [this]
  exact P_lt_P_add5 _

/-- Distinct indices give distinct values. -/
theorem P5_injective {A B : ℕ} (h : A ≠ B) : P (5 * A) ≠ P (5 * B) :=
  fun e => h (P5_strictMono.injective e)

/-- Growth bound: `P n ≤ 3 * 2 ^ n`. -/
theorem P_le (n : ℕ) : P n ≤ 3 * 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [P_succ3]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have : 3 * 2 ^ (k + 1) + 3 * 2 ^ k ≤ 3 * 2 ^ (k + 3) := by
        have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
        rw [e1, e3]; omega
      omega

/-- An integer `N ≠ 0` has at most `log₂ |N|` distinct prime factors. -/
theorem card_primeFactors_le_log (N : ℕ) (hN : N ≠ 0) : N.primeFactors.card ≤ Nat.log 2 N := by
  have h1 : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)
  exact Nat.le_log_of_pow_le (by norm_num) h1

/-- **Count of primes for a pair of distinct indices**: if `A ≠ B` and `A, B ≤ K`, then every prime dividing
`P (5 A) - P (5 B)` is among at most `15 K + 2` primes (log₂ of `3 * 2 ^ (5 K)` plus slack). -/
theorem primes_dividing_difference {A B K : ℕ} (hAB : A ≠ B) (hA : A ≤ K) (hB : B ≤ K) :
    let N := Int.natAbs ((P (5 * A) : ℤ) - P (5 * B))
    N ≠ 0 ∧ N.primeFactors.card ≤ 5 * K + 2 := by
  intro N
  have hne : (P (5 * A) : ℤ) - P (5 * B) ≠ 0 := by
    intro h; apply P5_injective hAB; exact_mod_cast sub_eq_zero.mp h
  have hN0 : N ≠ 0 := by simpa [N] using hne
  refine ⟨hN0, ?_⟩
  -- N ≤ max (P (5A)) (P (5B)) ≤ 3 * 2 ^ (5 K) < 2 ^ (5 K + 2)
  have hmax : N ≤ 3 * 2 ^ (5 * K) := by
    have hA' : P (5 * A) ≤ 3 * 2 ^ (5 * K) :=
      (P_le _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hB' : P (5 * B) ≤ 3 * 2 ^ (5 * K) :=
      (P_le _).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [N]
    omega
  have hlt : N < 2 ^ (5 * K + 2) := by
    have : 3 * 2 ^ (5 * K) < 2 ^ (5 * K + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := 5 * K); omega
    omega
  have hlog : Nat.log 2 N < 5 * K + 2 := Nat.log_lt_of_lt_pow hN0 hlt
  have := card_primeFactors_le_log N hN0
  omega

end PerrinI

#print axioms PerrinI.P5_injective
#print axioms PerrinI.P_le
#print axioms PerrinI.primes_dividing_difference

namespace PerrinI

section Field

variable {K : Type*} [Field K]

theorem root_power_step (x : K) (hx : x ^ 3 = x + 1) (k : ℕ) :
    x ^ (k + 3) = x ^ (k + 1) + x ^ k := by
  rw [pow_add, hx]; ring

theorem cycle_power_sum (x y z : K) (w k : ℕ) (hxy : x ^ w = y) (hyz : y ^ w = z) (hzx : z ^ w = x) :
    x ^ (w * k) + y ^ (w * k) + z ^ (w * k) = x ^ k + y ^ k + z ^ k := by
  rw [pow_mul, pow_mul, pow_mul, hxy, hyz, hzx]; ring

theorem power_period (x : K) {d a b : ℕ} (hd : x ^ d = 1) (hab : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have red (k : ℕ) : x ^ k = x ^ (k % d) := by
    calc x ^ k = x ^ (k % d) * (x ^ d) ^ (k / d) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ = x ^ (k % d) := by rw [hd, one_pow, mul_one]
  rw [red a, red b]
  exact congrArg (fun k : ℕ => x ^ k) hab

/-- From the three root equations and distinctness: `x + y + z = 0` and `x² + y² + z² = 2`. -/
theorem vieta_from_roots (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y + z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 = 2 := by
  have e1 : x ^ 2 + x * y + y ^ 2 = 1 := by
    have : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · linear_combination h
  have e2 : x ^ 2 + x * z + z ^ 2 = 1 := by
    have : (x - z) * (x ^ 2 + x * z + z ^ 2 - 1) = 0 := by linear_combination hx - hz
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hxz
    · linear_combination h
  have s : x + y + z = 0 := by
    have : (y - z) * (x + y + z) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hyz
    · exact h
  refine ⟨s, ?_⟩
  linear_combination 2 * e1 - (x + y - z) * s

theorem perrin_power_sum (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (n : ℕ) :
    (P n : K) = x ^ n + y ^ n + z ^ n := by
  obtain ⟨h1, h2⟩ := vieta_from_roots x y z hx hy hz hxy hxz hyz
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [P]
    | 1 => simpa [P] using h1.symm
    | 2 => simpa [P] using h2.symm
    | k + 3 =>
      rw [P_succ3, Nat.cast_add, ih (k + 1) (by omega), ih k (by omega),
        root_power_step x hx, root_power_step y hy, root_power_step z hz]
      ring

/-- **The certificate**: in a field of characteristic `p`, if the three distinct roots of `T³ - T - 1` are cycled by
`t ↦ t ^ w` and have order dividing `d`, and `A ≡ B w (mod d)`, then `p ∣ P(5A) - P(5B)`. -/
theorem perrin_cycle_dvd (p : ℕ) [CharP K p] (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1)
    (hz : z ^ 3 = z + 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w d A B : ℕ)
    (hcx : x ^ w = y) (hcy : y ^ w = z) (hcz : z ^ w = x)
    (hdx : x ^ d = 1) (hdy : y ^ d = 1) (hdz : z ^ d = 1) (hAB : A ≡ B * w [MOD d]) :
    (p : ℤ) ∣ (P (5 * A) : ℤ) - P (5 * B) := by
  have h5 : 5 * A ≡ w * (5 * B) [MOD d] := by
    have : w * (5 * B) = 5 * (B * w) := by ring
    rw [this]; exact Nat.ModEq.mul_left 5 hAB
  have key : (P (5 * A) : K) = P (5 * B) := by
    rw [perrin_power_sum x y z hx hy hz hxy hxz hyz, perrin_power_sum x y z hx hy hz hxy hxz hyz,
      power_period x hdx h5, power_period y hdy h5, power_period z hdz h5,
      cycle_power_sum x y z w (5 * B) hcx hcy hcz]
  have : (((P (5 * A) : ℤ) - P (5 * B) : ℤ) : K) = 0 := by
    push_cast; rw [key]; ring
  exact (CharP.intCast_eq_zero_iff K p _).mp this

end Field

end PerrinI

#print axioms PerrinI.perrin_cycle_dvd
