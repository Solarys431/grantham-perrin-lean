module

public import SharpOrient

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

theorem two_cycles {d p : ℕ} (H : Fibre d p) :
    ∃ a ∈ orientations d, ∃ b ∈ orientations d,
       a ≠ b ∧ CycleWitness p a ∧ CycleWitness p b := by
  obtain ⟨hp,he,n,hw⟩ := H
  subst d
  have aux (w : ℕ) (h : CycleWitness p w) : w % intrinsicOrder p ∈ orientations (intrinsicOrder p) := by
    obtain ⟨h1,h2,_⟩ := reduced_witness p w hp h
    exact mem_orientations.mpr ⟨h1, by exact_mod_cast h2⟩
  have hr := reverse_cycle hw
  refine ⟨_,aux n hw,_,aux _ hr,?_,reduce_cycle hp hw,reduce_cycle hp hr⟩
  intro e
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩ := hw
  have dx : x^intrinsicOrder p = 1 := by
    rw [intrinsicOrder_eq_orderOf p n x y z hx hy hz hxy hxz hyz cx cy cz]
    exact pow_orderOf_eq_one x
  have h := power_period x dx (show n ≡ n^2 [MOD intrinsicOrder p] from e)
  rw [sq,pow_mul,cx,cy] at h
  exact hyz h

theorem fibre_structure {d p : ℕ} (H : Fibre d p) :
    7 ≤ d ∧ Odd d ∧ ¬ 9 ∣ d ∧
    (∀ q ∈ d.primeFactors, q = 3 ∨ q % 3 = 1) ∧ 0 < (splitFactors d).card := by
  obtain ⟨a,ha,b,hb,ne,_,_⟩ := two_cycles H
  have two : 2 ≤ (orientations d).card :=
    calc 2 = ({a,b} : Finset ℕ).card := by simp [ne]
         ({a,b} : Finset ℕ).card ≤ (orientations d).card :=
           card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
  have nz : 0 < (splitFactors d).card := by
    have := two.trans (count_orientations d)
    by_contra! h
    rw [show (splitFactors d).card = 0 by omega, pow_zero] at this
    omega
  have h7 : 7 ≤ d := by
    obtain ⟨q,hq⟩ := card_pos.mp nz
    obtain ⟨hqd,hq3⟩ := mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqd
    have q7 : 7 ≤ q := by
      by_contra! h
      interval_cases q <;> contradiction
    exact q7.trans (Nat.le_of_dvd (by have := (mem_orientations.mp ha).1; omega)
      (Nat.mem_primeFactors.mp hqd).2.1)
  have hw := (mem_orientations.mp ha).2
  obtain ⟨hp,he,n,hn⟩ := H
  refine ⟨h7,he ▸ (cycled_props p n hp hn).2.2.2,no_nine hw,?_,nz⟩
  intro q hq
  by_cases eq : q = 3
  · exact Or.inl eq
  obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  exact Or.inr (local_order hq eq (hqd.trans hw)).1

end PerrinI.Sharp

#print axioms PerrinI.Sharp.fibre_structure
