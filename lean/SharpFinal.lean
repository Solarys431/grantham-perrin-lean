module

public import SharpCount

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

/-- All primes of this exact order with some cycling exponent, not merely those in a sample. -/
def primesAt (d : ℕ) : Set ℕ := {p | Fibre d p}

theorem finite_primesAt (d : ℕ) : (primesAt d).Finite := by
  apply (Set.finite_Iic (2 ^ d.sqrt : ℕ)).subset
  intro p h
  have H : Fibre d p := h
  obtain ⟨a,ha,_,_,_,ca,_⟩ := two_cycles H
  obtain ⟨N,hN,hB,hdiv⟩ := certificate H ha
  exact (Nat.le_of_dvd hN (hdiv p H ca)).trans hB

theorem no_order_91 : primesAt 91 = ∅ := by
  exact Set.eq_empty_of_forall_notMem fun _ h => no91 h

theorem log_bound {d : ℕ} (S : Finset ℕ) (hne : S.Nonempty) (hS : ∀ p ∈ S, Fibre d p) :
    (S.card : ℝ) ≤ (2:ℝ)^((splitFactors d).card-1) *
      ((d.sqrt : ℝ)*Real.log 2) / Real.log d.sqrt := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨h7,_,_,_,hr⟩ := fibre_structure (hS p hp)
  have hs : 2 ≤ d.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsr : 1 < (d.sqrt:ℝ) := by exact_mod_cast (show 1 < d.sqrt by omega)
  apply (le_div_iff₀ (Real.log_pos hsr)).mpr
  have e : 2 ^ (splitFactors d).card = 2 ^ ((splitFactors d).card - 1) * (2:ℕ) := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have z := incidence S hS
  rw [e] at z
  have hr' : (d.sqrt:ℝ)^(2*S.card) ≤
      ((2:ℝ)^d.sqrt)^(2 ^ ((splitFactors d).card-1)*2) := by exact_mod_cast z
  have t := Real.log_le_log (by positivity) hr'
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at t
  push_cast at t
  linarith only [t]

/-- Pointwise Perrin bound. No uniformity or primality hypothesis about d. -/
theorem sharp_fibre (d : ℕ) :
    (primesAt d).Finite ∧
    ((primesAt d).ncard : ℝ) ≤
      (2:ℝ)^((splitFactors d).card-1) * ((d.sqrt : ℝ)*Real.log 2) / Real.log d.sqrt := by
  have hf := finite_primesAt d
  refine ⟨hf, ?_⟩
  rcases (primesAt d).eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,Set.ncard_empty, Nat.cast_zero]
    have hn : 0 ≤ Real.log (d.sqrt:ℝ) := by
      by_cases z : d.sqrt = 0
      · simp [z]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ d.sqrt by omega))
    positivity
  have h := log_bound hf.toFinset ⟨p,hf.mem_toFinset.mpr hp⟩
    (fun _ hx => hf.mem_toFinset.mp hx)
  simpa only [Set.ncard_eq_toFinset_card _ hf] using h

end PerrinI.Sharp

#check PerrinI.Sharp.sharp_fibre
#print axioms PerrinI.Sharp.sharp_fibre
#print axioms PerrinI.Sharp.no_order_91
