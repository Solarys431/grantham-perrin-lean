module

public import PerrinGrantham.GranthamFinale
public import PerrinGrantham.Perrin

@[expose] public section

set_option autoImplicit false

/-!
# The last input for general Grantham: `LocalOrderBound`

For `g = minpoly ℤ α` (α a complex root of `f`, not a root of unity) and `N_b = Res(g, X^b - 1) ∈ ℤ`:
(A) every prime with local order `b` divides `N_b` (Bézout form of the resultant, evaluated at the local root);
(B) `N_b ≠ 0` (a common root would force `α^b = 1`);
(C) `|N_b| ≤ (R + 1)^(m b)` with `R` the Cauchy bound of `g` (resultant as a product over pairs of roots);
(D) hence at most `log₂ |N_b| ≤ m b log₂(R + 1)` primes have local order `b`.
-/

noncomputable section

namespace PerrinI.Grantham

open Polynomial Finset

theorem multiset_prod_le_pow_card (s : Multiset ℝ) (c : ℝ) (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ c) :
    s.prod ≤ c ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have ha := h a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have hs0 : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => (h x (Multiset.mem_cons_of_mem hx)).1)
    have hc0 : 0 ≤ c := ha.1.trans ha.2
    calc a * s.prod ≤ c * s.prod := mul_le_mul_of_nonneg_right ha.2 hs0
      _ ≤ c * c ^ Multiset.card s := mul_le_mul_of_nonneg_left ih' hc0
      _ = c ^ Multiset.card s * c := by ring

theorem natLog_le_logb (N : ℕ) (hN : N ≠ 0) : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
  have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 hN
  have h2 : ((2 : ℝ) ^ (Nat.log 2 N)) ≤ (N : ℝ) := by exact_mod_cast h1
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3

theorem norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun z => ‖z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]

theorem localOrderBound_proved : LocalOrderBound := by
  intro f hf α hα hnu
  classical
  have hint : IsIntegral ℤ α := ⟨f, hf, by rw [← aeval_def]; exact hα⟩
  set g := minpoly ℤ α with hgdef
  have hgm : g.Monic := minpoly.monic hint
  have hgd : 0 < g.natDegree := minpoly.natDegree_pos hint
  set φ : ℤ →+* ℂ := Int.castRingHom ℂ
  set R : ℝ := (cauchyBound (g.map φ) : ℝ) with hRdef
  have hR1 : 1 ≤ R := by exact_mod_cast one_le_cauchyBound _
  refine ⟨max 1 (g.natDegree * Real.logb 2 (R + 1)), le_max_left _ _, ?_⟩
  intro b hb s hs
  set q : ℤ[X] := X ^ b - C 1 with hqdef
  have hqm : q.Monic := monic_X_pow_sub_C 1 hb.ne'
  have hqd : q.natDegree = b := natDegree_X_pow_sub_C (1 : ℤ)
  set N : ℤ := resultant g q with hN
  -- (A) divisibility
  have hA : ∀ p ∈ s.filter (fun p => localOrder α p = b), (p : ℤ) ∣ N := by
    intro p hp
    rw [mem_filter] at hp
    have hpr := (hs p hp.1).1
    haveI : Fact p.Prime := ⟨hpr⟩
    set K := AlgebraicClosure (ZMod p)
    have hβb : (localRoot α p) ^ b = 1 := by
      have e := localOrder_eq α p hpr
      rw [hp.2] at e
      rw [e]; exact pow_orderOf_eq_one _
    obtain ⟨P, Q, _, _, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := g.natDegree) (n := q.natDegree)
      g q le_rfl le_rfl (Or.inl hgd.ne')
    have hev := congrArg (fun r => (r.map (Int.castRingHom K)).eval (localRoot α p)) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C] at hev
    rw [localRoot_spec α hint p] at hev
    have hq0 : (q.map (Int.castRingHom K)).eval (localRoot α p) = 0 := by
      simp [hqdef, hβb]
    rw [hq0] at hev
    simp only [zero_mul, zero_add, eq_intCast] at hev
    exact (CharP.intCast_eq_zero_iff K p N).mp hev.symm
  -- resultant over ℂ as a product over pairs of roots
  have hgmC : (g.map φ).Monic := hgm.map φ
  have hqmC : (q.map φ).Monic := hqm.map φ
  have hres : (N : ℂ) = (((g.map φ).roots ×ˢ (q.map φ).roots).map fun ij => ij.1 - ij.2).prod := by
    rw [← resultant_eq_prod_roots_sub (g.map φ) (q.map φ) hgmC hqmC (IsAlgClosed.splits _) (IsAlgClosed.splits _)]
    rw [hN, show ((resultant g q : ℤ) : ℂ) = φ (resultant g q) from rfl, ← resultant_map_map,
      hgm.natDegree_map, hqm.natDegree_map]
  -- (B) N ≠ 0
  have hN0 : N ≠ 0 := by
    intro hz
    have hprod : (((g.map φ).roots ×ˢ (q.map φ).roots).map fun ij => ij.1 - ij.2).prod = 0 := by
      rw [← hres, hz, Int.cast_zero]
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨⟨x, y⟩, hxy, hdiff⟩ := hprod
    rw [Multiset.mem_product] at hxy
    simp only at hxy hdiff
    have hxy' : x = y := sub_eq_zero.mp hdiff
    have hgx : aeval x g = 0 := by
      have := (mem_roots hgmC.ne_zero).mp hxy.1
      rw [IsRoot.def, eval_map] at this
      rw [aeval_def, algebraMap_int_eq]; exact this
    have hyb : y ^ b = 1 := by
      have := (mem_roots hqmC.ne_zero).mp hxy.2
      simp [hqdef] at this
      exact sub_eq_zero.mp this
    rw [← hxy'] at hyb
    -- α^b = 1
    have hintQ : IsIntegral ℚ α := hint.tower_top
    have hQ : minpoly ℚ α = g.map (algebraMap ℤ ℚ) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    have hxQ : aeval x (minpoly ℚ α) = 0 := by rw [hQ, aeval_map_algebraMap]; exact hgx
    have heq : minpoly ℚ α = minpoly ℚ x :=
      minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hintQ) hxQ (minpoly.monic hintQ)
    have hdvd : minpoly ℚ x ∣ (X ^ b - C 1 : ℚ[X]) := minpoly.dvd ℚ x (by simp [hyb])
    rw [← heq] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    have hαb : aeval α (X ^ b - C 1 : ℚ[X]) = 0 := by rw [hc, map_mul, minpoly.aeval, zero_mul]
    simp at hαb
    exact hnu b hb (sub_eq_zero.mp hαb)
  -- (C) size of N
  have hC : (N.natAbs : ℝ) ≤ (R + 1) ^ (g.natDegree * b) := by
    have e1 : (N.natAbs : ℝ) = ‖(N : ℂ)‖ := by
      rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [e1, hres, norm_multiset_prod_eq, Multiset.map_map]
    set M := (g.map φ).roots ×ˢ (q.map φ).roots
    have hbound : ∀ x ∈ M.map ((fun z : ℂ => ‖z‖) ∘ fun ij : ℂ × ℂ => ij.1 - ij.2), 0 ≤ x ∧ x ≤ R + 1 := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨⟨u, w⟩, huw, rfl⟩ := hx
      rw [Multiset.mem_product] at huw
      simp only [Function.comp]
      refine ⟨norm_nonneg _, ?_⟩
      have hu : ‖u‖ < R := by
        have := IsRoot.norm_lt_cauchyBound hgmC.ne_zero ((mem_roots hgmC.ne_zero).mp huw.1)
        exact_mod_cast this
      have hw : ‖w‖ = 1 := by
        have := (mem_roots hqmC.ne_zero).mp huw.2
        simp [hqdef] at this
        exact Complex.norm_eq_one_of_pow_eq_one (sub_eq_zero.mp this) hb.ne'
      calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
        _ ≤ R + 1 := by linarith
    have hcardM : Multiset.card (M.map ((fun z : ℂ => ‖z‖) ∘ fun ij : ℂ × ℂ => ij.1 - ij.2)) = g.natDegree * b := by
      rw [Multiset.card_map, Multiset.card_product]
      have h1 := (IsAlgClosed.splits (g.map φ)).natDegree_eq_card_roots
      have h2 := (IsAlgClosed.splits (q.map φ)).natDegree_eq_card_roots
      rw [hgm.natDegree_map] at h1
      rw [hqm.natDegree_map, hqd] at h2
      rw [← h1, ← h2]
    have := multiset_prod_le_pow_card _ (R + 1) hbound
    rwa [hcardM] at this
  -- (D) counting
  have hNa : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN0
  have hsub : s.filter (fun p => localOrder α p = b) ⊆ N.natAbs.primeFactors := by
    intro p hp
    have hpr := (hs p (mem_filter.mp hp).1).1
    rw [Nat.mem_primeFactors]
    exact ⟨hpr, Int.natCast_dvd.mp (hA p hp), hNa⟩
  have h1 : ((s.filter (fun p => localOrder α p = b)).card : ℝ) ≤ Nat.log 2 N.natAbs := by
    exact_mod_cast (card_le_card hsub).trans (card_primeFactors_le_log _ hNa)
  have h2 := natLog_le_logb _ hNa
  have h3 : Real.logb 2 (N.natAbs : ℝ) ≤ Real.logb 2 ((R + 1) ^ (g.natDegree * b)) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hNa) hC
  rw [Real.logb_pow] at h3
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc ((s.filter (fun p => localOrder α p = b)).card : ℝ) ≤ ((g.natDegree * b : ℕ) : ℝ) * Real.logb 2 (R + 1) :=
        h1.trans (h2.trans h3)
    _ = (g.natDegree * Real.logb 2 (R + 1)) * b := by push_cast; ring
    _ ≤ max 1 (g.natDegree * Real.logb 2 (R + 1)) * b :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hb0

end PerrinI.Grantham

end

#print axioms PerrinI.Grantham.localOrderBound_proved
