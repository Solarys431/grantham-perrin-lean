module

public import PerrinGrantham.MasterRankin

@[expose] public section

set_option autoImplicit false

namespace PerrinI.Rankin

open Finset

theorem maximal_small_divisor
    {n : ℕ} {B T : ℝ}
    (hT : 1 ≤ T)
    (hTn : T < (n : ℝ))
    (hprime : ∀ p ∈ n.primeFactors,
      (p : ℝ) ≤ B ^ 3) :
    ∃ m ∈ n.divisors,
      (m : ℝ) ≤ T ∧ T < (m : ℝ) * B ^ 3 := by
  classical
  have hn : n ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero] at hTn
    linarith

  let A : Finset ℕ :=
    n.divisors.filter (fun m => (m : ℝ) ≤ T)

  have hA : A.Nonempty := by
    exact ⟨1, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr
        ⟨one_dvd n, hn⟩, by simpa using hT⟩⟩

  let m := A.max' hA
  have hm : m ∈ A := Finset.max'_mem A hA
  have hmd : m ∈ n.divisors :=
    (Finset.mem_filter.mp hm).1
  have hmT : (m : ℝ) ≤ T :=
    (Finset.mem_filter.mp hm).2
  have hd : m ∣ n := (Nat.mem_divisors.mp hmd).1
  have hmpos : 0 < m :=
    Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)

  obtain ⟨k, hk⟩ := hd
  have hk1 : k ≠ 1 := by
    intro he
    rw [he, mul_one] at hk
    rw [hk] at hTn
    exact (not_lt_of_ge hmT) hTn

  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hmp : m * p ∣ n := by
    obtain ⟨l, hl⟩ := hpk
    exact ⟨l, by rw [hk, hl, mul_assoc]⟩

  have hpn : p ∣ n :=
    dvd_trans (dvd_mul_left p m) hmp

  have hpB := hprime p
    (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

  have hgt : T < ((m * p : ℕ) : ℝ) := by
    by_contra! he
    have hmem : m * p ∈ A :=
      Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hmp, hn⟩, he⟩
    have hle : m * p ≤ m :=
      Finset.le_max' A _ hmem
    have hlt : m < m * p := by
      simpa using Nat.mul_lt_mul_of_pos_left
        hp.one_lt hmpos
    exact (not_lt_of_ge hle) hlt

  rw [Nat.cast_mul] at hgt
  exact ⟨m, hmd, hmT,
    hgt.trans_le
      (mul_le_mul_of_nonneg_left hpB
        (by positivity))⟩

end PerrinI.Rankin

#print axioms PerrinI.Rankin.maximal_small_divisor
