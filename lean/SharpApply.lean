module

public import SharpChecks

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

/-- Fit the stronger estimate to the original counting machinery with K = 1.
The separate root-count constant C = 3 is unchanged. -/
theorem multiplicity_one (s : Finset ℕ) (wit : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ CycleWitness p (wit p)) :
    Rankin.multiplicityBound s intrinsicOrder 3 1 (3 / 2) := by
  intro d _hd
  set S := s.filter fun p => intrinsicOrder p = d
  have hf : ∀ p ∈ S, Fibre d p := by
    intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,e,_,(hs p h).2⟩
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨p,hp⟩ := h
  have h7 := (fibre_structure (hf p hp)).1
  have hs2 : (2:ℝ) ≤ d.sqrt := by exact_mod_cast (show 2 ≤ d.sqrt from Nat.le_sqrt.mpr (by omega))
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) hs2
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc : (splitFactors d).card ≤ d.primeFactors.card := card_filter_le _ _
  have pow : (2:ℝ)^((splitFactors d).card-1) ≤ (3:ℝ)^d.primeFactors.card := by
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [one_mul,show (3:ℝ)/2 - 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  apply (log_bound S ⟨p,hp⟩ hf).trans
  apply (div_le_iff₀ (hl2.trans_le hl)).mpr
  rw [← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul pow (Real.nat_sqrt_le_real_sqrt) (by positivity)
    (by positivity)) hl hl2.le (by positivity)

-- Same finite-set reduction as in ApplicazionePerrin, but with the new multiplicity proof.
theorem cycle_rarity :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, CycleComposite n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  classical
  obtain ⟨X₀, hX₀, hall⟩ := Rankin.master_target_proved 3 3 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨X₀, hX₀, fun X hX N hN => ?_⟩
  set s := N.biUnion (fun n => n.primeFactors) with hs
  have hmem : ∀ p ∈ s, p.Prime ∧ ∃ n, CycleWitness p n := by
    intro p hp
    rw [hs, mem_biUnion] at hp
    obtain ⟨n, hn, hpn⟩ := hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn, n, (hN n hn).1.2.2 p hpn⟩
  choose! wit hwit using fun p hp => (hmem p hp).2
  have hs' : ∀ p ∈ s, p.Prime ∧ CycleWitness p (wit p) := fun p hp => ⟨(hmem p hp).1, hwit p hp⟩
  have hodd : ∀ p ∈ s, Odd (intrinsicOrder p) := fun p hp =>
    (cycled_props p (wit p) (hs' p hp).1 (hs' p hp).2).2.2.2
  apply hall X hX s intrinsicOrder
  · intro p hp
    have c := cycled_props p (wit p) (hs' p hp).1 (hs' p hp).2
    exact ⟨(hs' p hp).1, c.1, c.2.1⟩
  · exact multiplicity_one s wit hs'
  · exact perrin_rootBlock s hodd
  · intro n hn
    obtain ⟨⟨h1, h2, h3⟩, hX'⟩ := hN n hn
    refine ⟨h1, h2, hX', ?_, ?_⟩
    · intro p hp
      rw [hs, mem_biUnion]
      exact ⟨n, hn, hp⟩
    · intro p hp
      exact (cycled_props p n (Nat.prime_of_mem_primeFactors hp) (h3 p hp)).2.2.1

/-- Reprove the signature-I theorem with the sharp local estimate. -/
theorem signature_rarity :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, PerrinSignatureI n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  obtain ⟨X₀,h₀,H⟩ := cycle_rarity
  exact ⟨X₀,h₀,fun X hX N hN => H X hX N fun n hn =>
    ⟨signatureI_cycleComposite n (hN n hn).1, (hN n hn).2⟩⟩

end PerrinI.Sharp

#check PerrinI.Sharp.multiplicity_one
#check PerrinI.Sharp.signature_rarity
#print axioms PerrinI.Sharp.multiplicity_one
#print axioms PerrinI.Sharp.signature_rarity
