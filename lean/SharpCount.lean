module

public import SharpPair

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

/-- A single nonzero integer covers the entire orientation, including split primes. -/
theorem certificate {d w p : ℕ} (H : Fibre d p) (hw : w ∈ orientations d) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^d.sqrt ∧
      ∀ q : ℕ, Fibre d q → CycleWitness q w → q ∣ N := by
  obtain ⟨hd,ho,_⟩ := fibre_structure H
  obtain ⟨a,b,ha,hb,has,hbs,ne,hab,hn⟩ := short_indices hd ho (mem_orientations.mp hw).2
  have diff : P a ≠ P b := by
    intro eq
    rcases P_collision ha hb ne eq with h|h
    · have : d = 28 := hn.symm.trans h
      rw [this] at ho
      exact (by decide : ¬ Odd 28) ho
    · have : d = 91 := hn.symm.trans h
      exact no91 (this ▸ H)
  refine ⟨((P a:ℤ)-P b).natAbs,?_,?_,?_⟩
  · omega
  · have u := (P_growth a ha).trans (Nat.pow_le_pow_right (by decide) has)
    have v := (P_growth b hb).trans (Nat.pow_le_pow_right (by decide) hbs)
    omega
  · intro q hq hqw
    have hh := trace_dvd hq.1 hq.2.1 hqw hab 1
    simpa using Int.natAbs_dvd_natAbs.mpr hh

theorem single_bound {d w : ℕ} (hw : w ∈ orientations d)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Fibre d p ∧ CycleWitness p w) :
    d.sqrt ^ S.card ≤ 2 ^ d.sqrt := by
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty,pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨N,hN,hB,hdiv⟩ := certificate (hS p hp).1 hw
  have sub : S ⊆ N.primeFactors := by
    intro q hq
    obtain ⟨f,c⟩ := hS q hq
    exact Nat.mem_primeFactors.mpr ⟨f.1,hdiv q f c,hN.ne'⟩
  calc d.sqrt ^ S.card = ∏ _q ∈ S, d.sqrt := by simp
       _ ≤ ∏ q ∈ S, q := prod_le_prod fun q hq => size_prime (hS q hq).1
       _ ≤ N := Nat.le_of_dvd hN ((prod_dvd_prod_of_subset S N.primeFactors id sub).trans
           (Nat.prod_primeFactors_dvd N))
       _ ≤ _ := hB


theorem incidence {d : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Fibre d p) :
    d.sqrt ^ (2*S.card) ≤ (2 ^ d.sqrt) ^ (2 ^ (splitFactors d).card) := by
  classical
  let W := orientations d
  let T (w : ℕ) := S.filter fun p => CycleWitness p w
  have two : 2*S.card ≤ ∑ w ∈ W, (T w).card := by
    simp only [T, card_filter]
    rw [sum_comm]
    calc 2*S.card = ∑ _p ∈ S, 2 := by simp [Nat.mul_comm]
         _ ≤ _ := by
           apply sum_le_sum
           intro p hp
           rw [← card_filter]
           obtain ⟨a,ha,b,hb,ne,ca,cb⟩ := two_cycles (hS p hp)
           rw [show 2 = ({a,b} : Finset ℕ).card by simp [ne]]
           exact card_le_card (insert_subset (mem_filter.mpr ⟨ha,ca⟩)
             (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,cb⟩)))
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,card_empty,mul_zero,pow_zero]
    exact Nat.one_le_pow _ _ (by positivity)
  have hs : 1 ≤ d.sqrt := Nat.le_sqrt.mpr (by have := (fibre_structure (hS p hp)).1; omega)
  calc d.sqrt ^ (2*S.card) ≤ d.sqrt ^ (∑ w ∈ W, (T w).card) := Nat.pow_le_pow_right hs two
       _ = ∏ w ∈ W, d.sqrt ^ (T w).card := by rw [Finset.prod_pow_eq_pow_sum]
       _ ≤ ∏ _w ∈ W, 2 ^ d.sqrt := by
         apply prod_le_prod
         intro w hw
         apply single_bound hw
         intro q hq
         exact ⟨hS q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
       _ = (2^d.sqrt)^W.card := by simp
       _ ≤ _ := Nat.pow_le_pow_right (by positivity) (count_orientations d)

end PerrinI.Sharp

#print axioms PerrinI.Sharp.incidence
