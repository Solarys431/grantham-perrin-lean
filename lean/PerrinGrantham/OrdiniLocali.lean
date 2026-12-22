module

public import PerrinGrantham.GranthamRarita

@[expose] public section

set_option autoImplicit false

/-!
# Grantham, general `f`: a root that is not a root of unity, and the local orders

* `prod_cyclotomic_of_roots_of_unity`: a monic `f ∈ ℤ[X]` all of whose complex roots are roots of unity is a product
  of cyclotomic polynomials. Hence a monic `f` that is *not* such a product has a complex root `α` that is not a root
  of unity (`exists_root_not_root_of_unity`).
* `localRoot α p`: a root of `minpoly ℤ α` in `AlgebraicClosure (ZMod p)`, chosen once for all `n`;
  `localOrder α p` its multiplicative order. For `p ∤ f(0)` it is an `OrderWitness` for `f`.
-/

noncomputable section

namespace PerrinI.Grantham

open Polynomial

theorem prod_cyclotomic_of_roots_of_unity :
    ∀ (N : ℕ) (f : ℤ[X]), f.Monic → f.natDegree ≤ N →
      (∀ z : ℂ, aeval z f = 0 → ∃ k, 0 < k ∧ z ^ k = 1) →
      ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod := by
  intro N
  induction N with
  | zero =>
    intro f hf hd _
    refine ⟨0, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact (Monic.natDegree_eq_zero hf).mp (by omega)
  | succ N ih =>
    intro f hf hd hroots
    by_cases h0 : f.natDegree = 0
    · exact ⟨0, by simpa using (Monic.natDegree_eq_zero hf).mp h0⟩
    -- a complex root
    have hdeg : (f.map (Int.castRingHom ℂ)).degree ≠ 0 := by
      rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [hf.leadingCoeff])]
      intro hz
      exact h0 (natDegree_eq_of_degree_eq_some hz)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
    have hza : aeval z f = 0 := by
      rw [aeval_def, ← eval_map, algebraMap_int_eq]; exact hz
    obtain ⟨k, hk, hzk⟩ := hroots z hza
    have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hzk⟩
    set m := orderOf z with hm
    have hm0 : 0 < m := hfin.orderOf_pos
    have hprim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
    have hcyc : cyclotomic m ℤ = minpoly ℤ z := cyclotomic_eq_minpoly hprim hm0
    have hint : IsIntegral ℤ z := hprim.isIntegral hm0
    have hdvd : cyclotomic m ℤ ∣ f := hcyc ▸ minpoly.isIntegrallyClosed_dvd hint hza
    obtain ⟨q, hq⟩ := hdvd
    have hqm : q.Monic := Monic.of_mul_monic_left (cyclotomic.monic m ℤ) (hq ▸ hf)
    have hdq : f.natDegree = (cyclotomic m ℤ).natDegree + q.natDegree := by
      rw [hq]; exact (cyclotomic.monic m ℤ).natDegree_mul hqm
    have hcd : 0 < (cyclotomic m ℤ).natDegree := by
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hm0
    obtain ⟨s, hs⟩ := ih q hqm (by omega) (by
      intro w hw
      apply hroots w
      rw [hq, map_mul, hw, mul_zero])
    exact ⟨m ::ₘ s, by rw [hq, hs, Multiset.map_cons, Multiset.prod_cons]⟩

/-- **A non-cyclotomic monic `f` has a complex root that is not a root of unity.** -/
theorem exists_root_not_root_of_unity (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ α : ℂ, aeval α f = 0 ∧ ∀ k, 0 < k → α ^ k ≠ 1 := by
  by_contra hcon
  push Not at hcon
  exact hnc (prod_cyclotomic_of_roots_of_unity _ f hf le_rfl hcon)

open Classical in
/-- A root of `minpoly ℤ α` in `AlgebraicClosure (ZMod p)`, chosen once and for all. -/
def localRoot (α : ℂ) (p : ℕ) [Fact p.Prime] : AlgebraicClosure (ZMod p) :=
  if h : ∃ β : AlgebraicClosure (ZMod p), ((minpoly ℤ α).map (Int.castRingHom _)).eval β = 0
  then Classical.choose h else 0

/-- The local order of `α` at `p`: the multiplicative order of `localRoot α p` (0 if `p` is not prime). -/
def localOrder (α : ℂ) (p : ℕ) : ℕ :=
  if hp : p.Prime then (haveI : Fact p.Prime := ⟨hp⟩; orderOf (localRoot α p)) else 0

theorem localRoot_spec (α : ℂ) (hint : IsIntegral ℤ α) (p : ℕ) [Fact p.Prime] :
    ((minpoly ℤ α).map (Int.castRingHom (AlgebraicClosure (ZMod p)))).eval (localRoot α p) = 0 := by
  have hdeg : ((minpoly ℤ α).map (Int.castRingHom (AlgebraicClosure (ZMod p)))).degree ≠ 0 := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by simp [(minpoly.monic hint).leadingCoeff])]
    intro hz
    have := minpoly.natDegree_pos hint
    rw [natDegree_eq_of_degree_eq_some hz] at this
    exact lt_irrefl 0 this
  have hex : ∃ β : AlgebraicClosure (ZMod p),
      ((minpoly ℤ α).map (Int.castRingHom (AlgebraicClosure (ZMod p)))).eval β = 0 :=
    IsAlgClosed.exists_root _ hdeg
  unfold localRoot
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem localOrder_eq (α : ℂ) (p : ℕ) (hp : p.Prime) :
    localOrder α p = (haveI : Fact p.Prime := ⟨hp⟩; orderOf (localRoot α p)) := by
  unfold localOrder; rw [dif_pos hp]

/-- **The local order is an order witness for `f`** at every prime `p ∤ f(0)`. -/
theorem orderWitness_localOrder (f : ℤ[X]) (hf : f.Monic) (α : ℂ) (hα : aeval α f = 0)
    (p : ℕ) (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.eval 0) :
    OrderWitness f p (localOrder α p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hint : IsIntegral ℤ α := ⟨f, hf, by rw [← aeval_def]; exact hα⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hα
  set K := AlgebraicClosure (ZMod p)
  have hroot := localRoot_spec α hint p
  refine ⟨K, inferInstance, inferInstance, localRoot α p, ?_, ?_, ?_⟩
  · rw [hq, Polynomial.map_mul, eval_mul, hroot, zero_mul]
  · intro h0
    have hz : ((minpoly ℤ α).map (Int.castRingHom K)).eval 0 = 0 := h0 ▸ hroot
    rw [eval_map, eval₂_at_zero, eq_intCast, CharP.intCast_eq_zero_iff K p] at hz
    apply hp0
    have : f.eval 0 = (minpoly ℤ α).eval 0 * q.eval 0 := by rw [hq, eval_mul]
    rw [this, ← coeff_zero_eq_eval_zero]
    exact hz.mul_right _
  · rw [localOrder_eq α p hp]

end PerrinI.Grantham

end

#print axioms PerrinI.Grantham.prod_cyclotomic_of_roots_of_unity
#print axioms PerrinI.Grantham.exists_root_not_root_of_unity
#print axioms PerrinI.Grantham.localRoot_spec
#print axioms PerrinI.Grantham.orderWitness_localOrder
