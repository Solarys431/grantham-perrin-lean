module

public import PerrinGrantham.MasterFinal
public import PerrinGrantham.GranthamTest
public import PerrinGrantham.RadiciDue

@[expose] public section

set_option autoImplicit false

/-!
# Grantham's test for a general `f`: rarity, given a bound on the primes of each local order

Let `f ∈ ℤ[X]` be monic and `h = 2 · (deg f)!`. Suppose that each prime `p ∤ f(0)` carries an order `d p`, realised by a
nonzero root of `f` in some field of characteristic `p`, and that at most `K · b` primes share the order `b`
(this is the input `hmult`, supplied for non-cyclotomic `f` by the resultant `Res(g, X^b - 1)`).
Then the composite `n ≤ X` passing the initial coprimality and the factorization step of Grantham's test are at most
`rate 2 X` for large `X`.
-/

noncomputable section

namespace PerrinI.Grantham

open Finset Polynomial

/-- A local order witness: `d` is the order of a nonzero root of `f` in some field of characteristic `p`. -/
def OrderWitness (f : ℤ[X]) (p d : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharP L p) (β : L),
    (f.map (Int.castRingHom L)).eval β = 0 ∧ β ≠ 0 ∧ orderOf β = d

theorem dvd_two_mul_factorial (m i : ℕ) (hi1 : 1 ≤ i) (him : i ≤ m) : i ∣ 2 * m.factorial :=
  (Nat.dvd_factorial hi1 him).mul_left 2

theorem not_dvd_eval_zero_of_gcd (f : ℤ[X]) (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (hg : Int.gcd n (f.eval 0 * f.discr) = 1) : ¬ (p : ℤ) ∣ f.eval 0 := by
  intro hd
  have h1 : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
  have h2 : (p : ℤ) ∣ f.eval 0 * f.discr := hd.mul_right _
  have hc : IsCoprime (n : ℤ) (f.eval 0 * f.discr) := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hu := hc.isUnit_of_dvd' h1 h2
  rcases Int.isUnit_iff.mp hu with h | h
  · have : p = 1 := by exact_mod_cast h
    exact hp.one_lt.ne' this
  · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    omega

theorem order_props (f : ℤ[X]) (hf : f.Monic) (p dp : ℕ) (hp : p.Prime) (hw : OrderWitness f p dp) :
    0 < dp ∧ dp ∣ p ^ (2 * f.natDegree.factorial) - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨L, _, _, β, hβ, hβ0, hord⟩ := hw
  obtain ⟨k, hk1, hkd, hpow⟩ := root_frobenius_returns f hf p β hβ
  have hdvd := orderOf_dvd_pow_sub_one_of_pow_eq β hβ0 p k _ hp.one_lt.le
    (dvd_two_mul_factorial _ k hk1 hkd) hpow
  rw [hord] at hdvd
  refine ⟨Nat.pos_of_ne_zero (fun h0 => ?_), hdvd⟩
  rw [h0, zero_dvd_iff] at hdvd
  have : 1 < p ^ (2 * f.natDegree.factorial) :=
    Nat.one_lt_pow (by positivity) hp.one_lt
  omega

/-- **Rarity for Grantham's test, given the multiplicity bound on local orders.** -/
theorem grantham_rarity_of_orders (f : ℤ[X]) (hf : f.Monic) (d : ℕ → ℕ) (K : ℝ) (hK : 1 ≤ K)
    (hd : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ f.eval 0 → OrderWitness f p (d p))
    (hmult : ∀ b : ℕ, 0 < b → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ ¬ (p : ℤ) ∣ f.eval 0) →
      ((s.filter (fun p => d p = b)).card : ℝ) ≤ K * b) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, PassesFactorization f n ∧ ¬ n.Prime ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate 2 X := by
  classical
  set h := 2 * f.natDegree.factorial with hh
  have hh2 : 2 ≤ h := by
    have := Nat.factorial_pos f.natDegree; rw [hh]; omega
  have hC : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨X₀, hX₀, hall⟩ := Rankin.master_target_proved h (h ^ 2) K 2 hh2 hC hK (by norm_num) le_rfl
  refine ⟨X₀, hX₀, fun X hX N hN => ?_⟩
  set s := N.biUnion (fun n => n.primeFactors) with hs
  have hmem : ∀ p ∈ s, p.Prime ∧ ¬ (p : ℤ) ∣ f.eval 0 := by
    intro p hp
    rw [hs, mem_biUnion] at hp
    obtain ⟨n, hn, hpn⟩ := hp
    obtain ⟨⟨_, _, hg, _⟩, _, _⟩ := hN n hn
    exact ⟨Nat.prime_of_mem_primeFactors hpn,
      not_dvd_eval_zero_of_gcd f n p (Nat.prime_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpn) hg⟩
  apply hall X hX s d
  · intro p hp
    obtain ⟨hpr, hp0⟩ := hmem p hp
    exact ⟨hpr, order_props f hf p (d p) hpr (hd p hpr hp0)⟩
  · intro b hb
    have h1 := hmult b hb s hmem
    have hb1 : (1 : ℝ) ≤ ((h ^ 2 : ℕ) : ℝ) ^ b.primeFactors.card := one_le_pow₀ (by exact_mod_cast hC)
    calc ((s.filter (fun p => d p = b)).card : ℝ) ≤ K * b := h1
      _ ≤ K * ((h ^ 2 : ℕ) : ℝ) ^ b.primeFactors.card * (b : ℝ) ^ ((2 : ℝ) - 1) := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
          have hK0 : 0 ≤ K := by linarith
          have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
          nlinarith [mul_le_mul_of_nonneg_left hb1 hK0]
  · intro b t hb _
    haveI : NeZero b := ⟨hb.ne'⟩
    have h1 := interval_roots_le b h t
    have h2 := rootsCount_le_general h (by omega) b hb
    have heq : (Finset.Ico t (t + b)).filter (fun x => x ^ h % b = 1 % b) =
        (Finset.Ico t (t + b)).filter (fun x : ℕ => ((x : ZMod b) ^ h = 1)) := by
      apply Finset.filter_congr
      intro x _
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
    rw [heq]
    exact_mod_cast h1.trans h2
  · intro n hn
    obtain ⟨⟨_, h1, hg, F, fs, hF⟩, hnp, hnX⟩ := hN n hn
    refine ⟨h1, hnp, hnX, ?_, ?_⟩
    · intro p hp; rw [hs, mem_biUnion]; exact ⟨n, hn, hp⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hp0 := not_dvd_eval_zero_of_gcd f n p hpr hpn hg
      obtain ⟨L, iL, cL, β, hβ, hβ0, hord⟩ := hd p hpr hp0
      obtain ⟨i, hi1, hid, hpow⟩ := root_returns_of_factorization f n p hpn F fs hF β hβ
      have := orderOf_dvd_pow_sub_one_of_pow_eq β hβ0 n i h (by omega) (dvd_two_mul_factorial _ i hi1 hid) hpow
      rwa [hord] at this

end PerrinI.Grantham

end

#print axioms PerrinI.Grantham.grantham_rarity_of_orders
