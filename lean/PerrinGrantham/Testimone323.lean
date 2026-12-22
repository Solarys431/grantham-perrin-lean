module

public import PerrinGrantham.GranthamTest

@[expose] public section

set_option autoImplicit false

/-!
# A Frobenius pseudoprime with `|f(0)| = 1`: `323 = 17 · 19` for `f = T² - 3T + 1`

In `(ZMod 323)[T]/(f)`: `T^323 = 3 - T` (a linear recurrence, evaluated by the kernel) and `T^{323²} = T`
(the automorphism `T ↦ 3 - T` swaps the roots). So `F₁ = 1`, `F₂ = f`, the Frobenius step holds and
`(-1)^1 = (5/323) = -1`. This is the regime `|f(0)| = 1` of Grantham's conjecture, which Corollary 4.4 does not cover.
-/

namespace PerrinI.Grantham.Witness323

open Polynomial

noncomputable abbrev fZ : ℤ[X] := X ^ 2 - 3 * X + 1
noncomputable abbrev g : (ZMod 323)[X] := X ^ 2 - 3 * X + 1

def seq : ℕ → ZMod 323 × ZMod 323
  | 0 => (0, 1)
  | k + 1 => (3 * (seq k).1 + (seq k).2, -(seq k).1)

set_option maxRecDepth 20000 in
theorem seq_323 : seq 323 = (-1, 3) := by decide

theorem g_monic : g.Monic := by unfold g; monicity!

theorem fZ_natDegree : fZ.natDegree = 2 := by unfold fZ; compute_degree!

local notation "r" => AdjoinRoot.root g

theorem g_natDegree : g.natDegree = 2 := by unfold g; compute_degree!

theorem discr_fZ : fZ.discr = 5 := by
  rw [discr_of_degree_eq_two (by unfold fZ; compute_degree!)]
  norm_num [fZ, coeff_X, coeff_one, coeff_X_pow]

theorem eval_fZ : fZ.eval 0 = 1 := by simp [fZ]

theorem root_sq : r ^ 2 = 3 * r - 1 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_one, eval₂_ofNat] at h
  linear_combination h

theorem root_pow (k : ℕ) : r ^ k = AdjoinRoot.of g (seq k).1 * r + AdjoinRoot.of g (seq k).2 := by
  induction k with
  | zero => simp [seq]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [seq, map_add, map_mul, map_neg, map_ofNat]
    linear_combination (AdjoinRoot.of g (seq k).1) * root_sq

theorem root_pow_323 : r ^ 323 = 3 - r := by
  rw [root_pow, seq_323]
  simp only [map_neg, map_one, map_ofNat]
  ring

theorem eval_conj : g.eval₂ (AdjoinRoot.of g) (3 - r) = 0 := by
  simp only [g, eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_one, eval₂_ofNat]
  linear_combination root_sq

/-- The automorphism `T ↦ 3 - T`. -/
noncomputable def σ : AdjoinRoot g →+* AdjoinRoot g := AdjoinRoot.lift (AdjoinRoot.of g) (3 - r) eval_conj

theorem root_pow_323_sq : r ^ (323 ^ 2) = r := by
  have hs : σ r = 3 - r := AdjoinRoot.lift_root eval_conj
  calc r ^ (323 ^ 2) = (r ^ 323) ^ 323 := by rw [← pow_mul, sq]
    _ = (σ r) ^ 323 := by rw [root_pow_323, hs]
    _ = σ (r ^ 323) := by rw [map_pow]
    _ = r := by rw [root_pow_323, map_sub, map_ofNat, hs]; ring

theorem dvd_of_mk_eq_zero (p : (ZMod 323)[X]) (h : AdjoinRoot.mk g p = 0) : g ∣ p :=
  (AdjoinRoot.mk_eq_zero).mp h

theorem dvd_pow_sq : g ∣ X ^ (323 ^ 2) - X :=
  dvd_of_mk_eq_zero _ (by rw [map_sub, map_pow, AdjoinRoot.mk_X, root_pow_323_sq, sub_self])

theorem dvd_pow : g ∣ X ^ 323 - (3 - X) :=
  dvd_of_mk_eq_zero _ (by rw [map_sub, map_pow, AdjoinRoot.mk_X, root_pow_323, map_sub, map_ofNat,
    AdjoinRoot.mk_X, sub_self])

theorem dvd_frobenius : g ∣ g.comp (X ^ 323) :=
  dvd_of_mk_eq_zero _ (by
    simp only [g, add_comp, sub_comp, pow_comp, X_comp, mul_comp, one_comp, ofNat_comp, map_add, map_sub,
      map_pow, map_mul, map_one, AdjoinRoot.mk_X, root_pow_323]
    simp only [map_natCast, Nat.cast_ofNat, map_ofNat]
    linear_combination root_sq)

/-- **`323` is a Frobenius pseudoprime for `T² - 3T + 1`** (with `f(0) = 1`). -/
theorem frobenius_pseudoprime_323 : FrobeniusPseudoprime fZ 323 := by
  have hmap : fZ.map (Int.castRingHom (ZMod 323)) = g := by simp [fZ, g]
  have hmon := g_monic
  have h323 : (323 : (ZMod 323)[X]) = 0 := by
    have : ((323 : ℕ) : (ZMod 323)[X]) = 0 := by rw [← map_natCast C, ZMod.natCast_self, C_0]
    exact_mod_cast this
  refine ⟨⟨⟨161, by norm_num⟩, by norm_num, ?_, fun i => if i = 2 then g else 1,
    fun i => if i = 0 then g else if i = 1 then g else 1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, by norm_num⟩
  · rw [discr_fZ, eval_fZ]
    rfl
  · simp [hmap]
  · intro i hi1 hid
    rw [fZ_natDegree] at hid
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · -- F₁ = 1, f₁ = f
      refine ⟨⟨monic_one, ?_⟩, by simp⟩
      show Ideal.span ({X ^ 323 ^ 1 - X, g} : Set (ZMod 323)[X]) = Ideal.span {1}
      rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one, pow_one]
      set I := Ideal.span ({X ^ 323 - X, g} : Set (ZMod 323)[X])
      have hg : g ∈ I := Ideal.subset_span (by simp)
      have ha : (X ^ 323 - X : (ZMod 323)[X]) ∈ I := Ideal.subset_span (by simp)
      obtain ⟨q, hq⟩ := dvd_pow
      have hlin : (3 - 2 * X : (ZMod 323)[X]) ∈ I := by
        have e : (3 - 2 * X : (ZMod 323)[X]) = (X ^ 323 - X) - g * q := by rw [← hq]; ring
        rw [e]; exact I.sub_mem ha (I.mul_mem_right q hg)
      have e1 : (1 : (ZMod 323)[X]) = 194 * (3 - 2 * X) * (3 - 2 * X) - 776 * g := by
        unfold g; linear_combination (-3) * h323
      rw [e1]
      exact I.sub_mem (I.mul_mem_left _ hlin) (I.mul_mem_left _ hg)
    · -- F₂ = f, f₂ = 1
      refine ⟨⟨hmon, ?_⟩, ?_⟩
      · simp only [show (2 - 1 : ℕ) = 1 from rfl, if_pos rfl, one_ne_zero, if_false]
        apply le_antisymm
        · rw [Ideal.span_le]
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          rcases hp with h | h
          · rw [h]; exact dvd_pow_sq
          · rw [h]
        · rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.subset_span (by simp)
      · simp only [show (2 - 1 : ℕ) = 1 from rfl, two_ne_zero, one_ne_zero, if_false, if_pos rfl]
        have := mul_divByMonic_cancel_left (1 : (ZMod 323)[X]) hmon
        rw [mul_one] at this
        exact this.symm
  · rw [fZ_natDegree]; simp
  · intro i hi hid
    rw [fZ_natDegree] at hid
    have : i = 2 := by omega
    subst this
    simp only [if_pos rfl]
    exact (modByMonic_eq_zero_iff_dvd hmon).mpr dvd_frobenius
  · unfold JacobiStep
    rw [fZ_natDegree, discr_fZ]
    have hfilt : (Finset.Icc 1 2).filter (fun i => Even i) = {2} := by decide
    rw [hfilt, Finset.sum_singleton]
    beta_reduce
    rw [if_pos rfl, g_natDegree]
    norm_num

end PerrinI.Grantham.Witness323

#print axioms PerrinI.Grantham.Witness323.frobenius_pseudoprime_323
