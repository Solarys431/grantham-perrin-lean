module

public import PerrinGrantham.GranthamCongettura

@[expose] public section

set_option autoImplicit false
set_option pp.funBinderTypes true

/-! Final audit for the general Grantham theorem: statement, definitions, and non-vacuity of the test. -/

open Polynomial PerrinI.Grantham

#check @PerrinI.Grantham.grantham_conjecture
#print axioms PerrinI.Grantham.grantham_conjecture
#print PerrinI.Grantham.FrobeniusPseudoprime
#print PerrinI.Grantham.FrobeniusProbablePrime
#print PerrinI.Grantham.FactorizationStep
#print PerrinI.Grantham.FrobeniusStep
#print PerrinI.Grantham.JacobiStep
#print PerrinI.Grantham.IsGcmd

/-- Non-vacuity of the definition: the prime `3` is a Frobenius probable prime for `f = X - 2`
(Grantham's Corollary 3.6), with `F₁ = X - 2`, `f₁ = 1`. -/
theorem three_frobenius_probable_prime : FrobeniusProbablePrime (X - C 2 : ℤ[X]) 3 := by
  have hdeg : (X - C 2 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C 2
  have hC2 : (C 2 : (ZMod 3)[X]) = 2 := map_ofNat C 2
  have hmap : (X - C 2 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X - C 2 := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_ofNat, hC2]
  have hmon : (X - C 2 : (ZMod 3)[X]).Monic := monic_X_sub_C 2
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [show (3 : (ZMod 3)[X]) = C 3 from (map_ofNat C 3).symm, show (3 : ZMod 3) = 0 from rfl, C_0]
  have hdiv : (X - C 2 : (ZMod 3)[X]) /ₘ (X - C 2) = 1 := by
    have := mul_divByMonic_cancel_left (1 : (ZMod 3)[X]) hmon
    rwa [mul_one] at this
  refine ⟨⟨1, by norm_num⟩, by norm_num, ?_, fun _ => X - C 2, fun i => if i = 0 then X - C 2 else 1, ?_, ?_, ?_⟩
  · rw [discr_of_degree_eq_one (degree_X_sub_C 2), mul_one,
      show eval 0 (X - C 2 : ℤ[X]) = -2 by simp]
    rfl
  · refine ⟨by beta_reduce; rw [if_pos rfl, hmap], ?_, by rw [hdeg]; simp⟩
    intro i hi1 hid
    rw [hdeg] at hid
    have hi : i = 1 := by omega
    subst hi
    refine ⟨⟨hmon, ?_⟩, ?_⟩
    · apply le_antisymm
      · rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        rcases hp with rfl | rfl
        · refine ⟨X ^ 2 + 2 * X, ?_⟩
          rw [hC2]
          linear_combination X * h3
        · simp
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
    · show (1 : (ZMod 3)[X]) = (X - C 2) /ₘ (X - C 2)
      rw [hdiv]
  · intro i hi hid; rw [hdeg] at hid; omega
  · unfold JacobiStep
    rw [hdeg, discr_of_degree_eq_one (degree_X_sub_C 2)]
    simp [Finset.filter_singleton, jacobiSym.one_left]

#print axioms three_frobenius_probable_prime

/-- Non-vacuity of `FrobeniusPseudoprime`: `341 = 11 · 31`, the least Fermat pseudoprime to base 2, is a Frobenius
pseudoprime for `f = X - 2` (Grantham, Theorem 4.1), with `F₁ = X - 2`, `f₁ = 1`. -/
theorem frobenius_pseudoprime_341 : FrobeniusPseudoprime (X - C 2 : ℤ[X]) 341 := by
  have hdeg : (X - C 2 : ℤ[X]).natDegree = 1 := natDegree_X_sub_C 2
  have hmap : (X - C 2 : ℤ[X]).map (Int.castRingHom (ZMod 341)) = X - C 2 := by
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hmon : (X - C 2 : (ZMod 341)[X]).Monic := monic_X_sub_C 2
  have hdiv : (X - C 2 : (ZMod 341)[X]) /ₘ (X - C 2) = 1 := by
    have := mul_divByMonic_cancel_left (1 : (ZMod 341)[X]) hmon
    rwa [mul_one] at this
  have h10 : (2 : ZMod 341) ^ 10 = 1 := by decide
  have hfermat : (2 : ZMod 341) ^ 341 = 2 := by
    rw [show (341 : ℕ) = 10 * 34 + 1 from rfl, pow_succ, pow_mul, h10, one_pow, one_mul]
  refine ⟨⟨⟨170, by norm_num⟩, by norm_num, ?_, fun _ => X - C 2, fun i => if i = 0 then X - C 2 else 1, ?_, ?_, ?_⟩, ?_⟩
  · rw [discr_of_degree_eq_one (degree_X_sub_C 2), mul_one,
      show eval 0 (X - C 2 : ℤ[X]) = -2 by simp]
    rfl
  · refine ⟨by beta_reduce; rw [if_pos rfl, hmap], ?_, by rw [hdeg]; simp⟩
    intro i hi1 hid
    rw [hdeg] at hid
    have hi : i = 1 := by omega
    subst hi
    refine ⟨⟨hmon, ?_⟩, ?_⟩
    · apply le_antisymm
      · rw [Ideal.span_le]
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        rcases hp with h | h
        · rw [h, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, pow_one, hfermat, sub_self]
        · rw [h, if_pos trivial]
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span (by simp)
    · show (1 : (ZMod 341)[X]) = (X - C 2) /ₘ (X - C 2)
      rw [hdiv]
  · intro i hi hid; rw [hdeg] at hid; omega
  · unfold JacobiStep
    rw [hdeg, discr_of_degree_eq_one (degree_X_sub_C 2)]
    simp [Finset.filter_singleton, jacobiSym.one_left]
  · norm_num

#print axioms frobenius_pseudoprime_341
