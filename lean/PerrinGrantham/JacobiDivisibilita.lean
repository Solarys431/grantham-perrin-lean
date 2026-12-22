module

public import PerrinGrantham.GranthamTest

@[expose] public section

set_option autoImplicit false

/-!
# The Jacobi step divides exactly: `i ∣ deg Fᵢ`

If `n` passes the factorization and Frobenius steps and `p ∣ n` with `p ∤ disc f`, the roots of `Fᵢ` modulo `p`
split into free orbits of length exactly `i` under `β ↦ β^n`, hence `i ∣ deg Fᵢ`, and the natural division
`deg Fᵢ / i` in `JacobiStep` is exact (as in Grantham's Theorem 3.1 for primes).

Part 1 (this section): the orbit count, for any finite set closed under `β ↦ β^n` with `β^{nⁱ} = β` and no
earlier return.
-/

namespace PerrinI.Grantham

open Finset

theorem orbit_card_dvd {K : Type*} [Field K] [DecidableEq K] (n i : ℕ) (hi : 1 ≤ i) :
    ∀ (T : Finset K), (∀ γ ∈ T, γ ^ n ∈ T) → (∀ γ ∈ T, γ ^ (n ^ i) = γ) →
      (∀ γ ∈ T, ∀ j, 1 ≤ j → j < i → γ ^ (n ^ j) ≠ γ) → i ∣ T.card := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hcl hret hfree
    rcases T.eq_empty_or_nonempty with h0 | ⟨β, hβ⟩
    · simp [h0]
    -- iterates stay in T
    have hiter : ∀ γ ∈ T, ∀ k, γ ^ (n ^ k) ∈ T := by
      intro γ hγ k
      induction k with
      | zero => simpa using hγ
      | succ k ihk => rw [pow_succ, pow_mul]; exact hcl _ ihk
    set O := (range i).image (fun k => β ^ (n ^ k)) with hO
    have hOT : O ⊆ T := by
      intro x hx
      rw [hO, mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact hiter β hβ k
    -- shifting exponents
    have hshift : ∀ a b : ℕ, a ≤ b → (β ^ (n ^ a)) ^ (n ^ (b - a)) = β ^ (n ^ b) := by
      intro a b hab
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hab]
    have hcardO : O.card = i := by
      rw [hO, card_image_of_injOn, card_range]
      intro a ha b hb hab
      simp only [coe_range, Set.mem_Iio] at ha hb
      simp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · -- β^{n^a} = β^{n^b}, a < b: raise to n^{i-b}
        have h1 : (β ^ (n ^ a)) ^ (n ^ (i - b)) = (β ^ (n ^ b)) ^ (n ^ (i - b)) := by rw [hab]
        rw [hshift b i hb.le, hret β hβ, ← pow_mul, ← pow_add] at h1
        exact hfree β hβ (a + (i - b)) (by omega) (by omega) h1
      · have h1 : (β ^ (n ^ b)) ^ (n ^ (i - a)) = (β ^ (n ^ a)) ^ (n ^ (i - a)) := by rw [hab]
        rw [hshift a i ha.le, hret β hβ, ← pow_mul, ← pow_add] at h1
        exact hfree β hβ (b + (i - a)) (by omega) (by omega) h1
    -- the rest is closed
    set T' := T \ O with hT'
    have hlt : T' ⊂ T := by
      rw [hT']
      apply sdiff_ssubset hOT
      exact ⟨β, by rw [hO, mem_image]; exact ⟨0, by simp; omega, by simp⟩⟩
    have hcl' : ∀ γ ∈ T', γ ^ n ∈ T' := by
      intro γ hγ
      rw [hT', mem_sdiff] at hγ ⊢
      refine ⟨hcl γ hγ.1, fun hmem => hγ.2 ?_⟩
      rw [hO, mem_image] at hmem ⊢
      obtain ⟨k, hk, hkeq⟩ := hmem
      rw [mem_range] at hk
      -- γ = (γ^n)^{n^{i-1}} = β^{n^{k+i-1}}, and reduce the exponent mod i
      have hγ1 : γ = (γ ^ n) ^ (n ^ (i - 1)) := by
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hi, hret γ hγ.1]
      have hγ2 : γ = β ^ (n ^ (k + (i - 1))) := by
        rw [hγ1, ← hkeq, ← pow_mul, ← pow_add]
      by_cases hki : k + (i - 1) < i
      · exact ⟨k + (i - 1), mem_range.mpr hki, hγ2.symm⟩
      · obtain ⟨m, hm⟩ : ∃ m, k + (i - 1) = i + m := ⟨k + (i - 1) - i, by omega⟩
        refine ⟨m, mem_range.mpr (by omega), ?_⟩
        rw [hγ2, hm, pow_add, pow_mul, hret β hβ]
    have h' := ih T' hlt hcl' (fun γ hγ => hret γ (mem_sdiff.mp hγ).1)
      (fun γ hγ => hfree γ (mem_sdiff.mp hγ).1)
    have hcard : T.card = T'.card + O.card := by
      rw [hT', card_sdiff_add_card_eq_card hOT]
    rw [hcard, hcardO]
    exact dvd_add h' (dvd_refl i)

open Polynomial

theorem split_step (f : ℤ[X]) (n : ℕ) (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs)
    (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ f.natDegree) : fs (j - 1) = F j * fs j := by
  obtain ⟨⟨hmon, hspan⟩, hdiv⟩ := hF.2.1 j hj1 hjd
  have hmem : fs (j - 1) ∈ Ideal.span ({F j} : Set (ZMod n)[X]) := by
    rw [← hspan]; exact Ideal.subset_span (by simp)
  have hdvd : F j ∣ fs (j - 1) := Ideal.mem_span_singleton.mp hmem
  rw [hdiv]
  have := modByMonic_add_div (fs (j - 1)) (F j)
  rw [(modByMonic_eq_zero_iff_dvd hmon).mpr hdvd, zero_add] at this
  exact this.symm

theorem fs_dvd_fs (f : ℤ[X]) (n : ℕ) (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs)
    (a b : ℕ) (hab : a ≤ b) (hbd : b ≤ f.natDegree) : fs b ∣ fs a := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact dvd_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have h1 := split_step f n F fs hF (b + 1) (by omega) hbd
      simp only [Nat.add_sub_cancel] at h1
      exact (Dvd.intro_left _ h1.symm).trans (ih (by omega) (by omega))
    · have : a = b + 1 := by omega
      subst this; exact dvd_refl _

/-- Modulo a prime `p ∤ disc f`, the monic `f` is separable. -/
theorem separable_mod_p (f : ℤ[X]) (hf : f.Monic) (hd : 0 < f.natDegree) (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] (hdisc : ¬ (p : ℤ) ∣ f.discr) :
    (f.map (Int.castRingHom K)).Separable := by
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp hd
  obtain ⟨P, Q, _, _, hPQ⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1)
    f (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl hd.ne')
  rw [resultant_deriv hdeg, hf.leadingCoeff, mul_one] at hPQ
  set c : K := ((((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr : ℤ)) : K) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; push_cast
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    intro h0
    exact hdisc ((CharP.intCast_eq_zero_iff K p _).mp h0)
  have hmap := congrArg (Polynomial.map (Int.castRingHom K)) hPQ
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, Polynomial.map_C] at hmap
  rw [separable_def]
  refine ⟨P.map (Int.castRingHom K) * C c⁻¹, Q.map (Int.castRingHom K) * C c⁻¹, ?_⟩
  have : (Int.castRingHom K) (((-1 : ℤ) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr)) = c := by
    rw [hc]; rfl
  rw [this] at hmap
  calc P.map (Int.castRingHom K) * C c⁻¹ * f.map (Int.castRingHom K) +
        Q.map (Int.castRingHom K) * C c⁻¹ * derivative (f.map (Int.castRingHom K))
      = C c⁻¹ * (f.map (Int.castRingHom K) * P.map (Int.castRingHom K) +
          derivative (f.map (Int.castRingHom K)) * Q.map (Int.castRingHom K)) := by ring
    _ = 1 := by rw [hmap, ← C_mul, inv_mul_cancel₀ hc0, C_1]

/-- **The Jacobi step divides exactly**: `i ∣ deg Fᵢ`. -/
theorem jacobi_dvd (f : ℤ[X]) (hf : f.Monic) (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (hdisc : ¬ (p : ℤ) ∣ f.discr) (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs)
    (hFr : FrobeniusStep f n F) (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ f.natDegree) : i ∣ (F i).natDegree := by
  classical
  rcases Nat.eq_or_lt_of_le hi1 with h1 | h2
  · rw [← h1]; exact one_dvd _
  haveI : Fact p.Prime := ⟨hp⟩
  set K := AlgebraicClosure (ZMod p)
  let ψ : ZMod n →+* K := ZMod.castHom hpn K
  have hψ : ∀ q : ℤ[X], (q.map (Int.castRingHom (ZMod n))).map ψ = q.map (Int.castRingHom K) := by
    intro q; rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hd : 0 < f.natDegree := by omega
  have hsep := separable_mod_p f hf hd p (K := K) hdisc
  have hmonF : ∀ j, 1 ≤ j → j ≤ f.natDegree → (F j).Monic := fun j h1 h2 => (hF.2.1 j h1 h2).1.1
  set G := (F i).map ψ with hG
  have hGm : G.Monic := (hmonF i hi1 hid).map ψ
  -- G ∣ f̄, so G is separable
  have hGf : G ∣ f.map (Int.castRingHom K) := by
    rw [← hψ, ← hF.1]
    have h1 : F i ∣ fs (i - 1) := Dvd.intro _ (split_step f n F fs hF i hi1 hid).symm
    exact Polynomial.map_dvd ψ (h1.trans (fs_dvd_fs f n F fs hF 0 (i - 1) (by omega) (by omega)))
  have hGsep : G.Separable := hsep.of_dvd hGf
  set T := G.roots.toFinset with hT
  have hcardT : T.card = (F i).natDegree := by
    rw [hT, Multiset.toFinset_card_of_nodup (nodup_roots hGsep)]
    have hnd : G.natDegree = (F i).natDegree := (hmonF i hi1 hid).natDegree_map ψ
    have h := (IsAlgClosed.splits G).natDegree_eq_card_roots
    omega
  rw [← hcardT]
  have hroot : ∀ β ∈ T, G.eval β = 0 := by
    intro β hβ; rw [hT, Multiset.mem_toFinset, mem_roots hGm.ne_zero] at hβ; exact hβ
  have hmemT : ∀ β : K, G.eval β = 0 → β ∈ T := by
    intro β hβ; rw [hT, Multiset.mem_toFinset, mem_roots hGm.ne_zero]; exact hβ
  apply orbit_card_dvd n i hi1 T
  · -- closure under β ↦ β^n (Frobenius step)
    intro β hβ
    apply hmemT
    have hdvd : F i ∣ (F i).comp (X ^ n) := (modByMonic_eq_zero_iff_dvd (hmonF i hi1 hid)).mp (hFr i h2 hid)
    obtain ⟨q, hq⟩ := hdvd
    have := congrArg (fun r => (r.map ψ).eval β) hq
    simp only [Polynomial.map_comp, Polynomial.map_pow, map_X, eval_comp, eval_pow, eval_X,
      Polynomial.map_mul, eval_mul] at this
    rw [this, hroot β hβ, zero_mul]
  · -- return after i steps
    intro β hβ
    obtain ⟨q, hq⟩ := dvd_of_factorization f n F fs hF i hi1 hid
    have := congrArg (fun r => (r.map ψ).eval β) hq
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X,
      Polynomial.map_mul, eval_mul] at this
    rw [← hG, hroot β hβ, zero_mul] at this
    exact sub_eq_zero.mp this
  · -- no earlier return (squarefreeness of f mod p)
    intro β hβ j hj1 hji heq
    have hβG := hroot β hβ
    -- β is a root of fs'(j) and of F'_j
    have hfsj : ((fs j).map ψ).eval β = 0 := by
      have hdv : F i ∣ fs j := (Dvd.intro _ (split_step f n F fs hF i hi1 hid).symm).trans
        (fs_dvd_fs f n F fs hF j (i - 1) (by omega) (by omega))
      obtain ⟨q, hq⟩ := hdv
      rw [hq, Polynomial.map_mul, eval_mul, ← hG, hβG, zero_mul]
    have hFj : ((F j).map ψ).eval β = 0 := by
      obtain ⟨⟨_, hspan⟩, _⟩ := hF.2.1 j hj1 (by omega)
      have hmem : F j ∈ Ideal.span ({X ^ (n ^ j) - X, fs (j - 1)} : Set (ZMod n)[X]) := by
        rw [hspan]; exact Ideal.mem_span_singleton_self _
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
      have hfsj1 : ((fs (j - 1)).map ψ).eval β = 0 := by
        rw [split_step f n F fs hF j hj1 (by omega), Polynomial.map_mul, eval_mul, hfsj, mul_zero]
      rw [← hab]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        eval_add, eval_mul, eval_sub, eval_pow, eval_X, heq, sub_self, mul_zero, zero_add, hfsj1]
    -- (X - β)² ∣ f̄, contradicting squarefreeness
    have hsq : (X - C β) * (X - C β) ∣ f.map (Int.castRingHom K) := by
      have h1 : (X - C β) ∣ (F j).map ψ := dvd_iff_isRoot.mpr hFj
      have h2 : (X - C β) ∣ (fs j).map ψ := dvd_iff_isRoot.mpr hfsj
      have h3 : ((F j).map ψ) * ((fs j).map ψ) ∣ f.map (Int.castRingHom K) := by
        rw [← Polynomial.map_mul, ← split_step f n F fs hF j hj1 (by omega), ← hψ, ← hF.1]
        exact Polynomial.map_dvd ψ (fs_dvd_fs f n F fs hF 0 (j - 1) (by omega) (by omega))
      exact (mul_dvd_mul h1 h2).trans h3
    have := hsep.squarefree _ hsq
    exact not_isUnit_X_sub_C β this

/-- **Exactness of the Jacobi step for every `n` passing the first two steps**: with the initial coprimality,
`i ∣ deg Fᵢ` for all `1 ≤ i ≤ deg f`, so `deg Fᵢ / i` in `JacobiStep` is an exact division. -/
theorem jacobi_exact (f : ℤ[X]) (hf : f.Monic) (n : ℕ) (hn : 1 < n)
    (hg : Int.gcd n (f.eval 0 * f.discr) = 1) (F fs : ℕ → (ZMod n)[X])
    (hF : FactorizationStep f n F fs) (hFr : FrobeniusStep f n F) :
    ∀ i, 1 ≤ i → i ≤ f.natDegree → i ∣ (F i).natDegree := by
  intro i hi1 hid
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hdisc : ¬ (p : ℤ) ∣ f.discr := by
    intro hd
    have h1 : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
    have h2 : (p : ℤ) ∣ f.eval 0 * f.discr := hd.mul_left _
    have hc : IsCoprime (n : ℤ) (f.eval 0 * f.discr) := Int.isCoprime_iff_gcd_eq_one.mpr hg
    rcases Int.isUnit_iff.mp (hc.isUnit_of_dvd' h1 h2) with h | h
    · exact hp.one_lt.ne' (by exact_mod_cast h)
    · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      omega
  exact jacobi_dvd f hf n p hp hpn hdisc F fs hF hFr i hi1 hid

end PerrinI.Grantham

#print axioms PerrinI.Grantham.orbit_card_dvd
#print axioms PerrinI.Grantham.separable_mod_p
#print axioms PerrinI.Grantham.jacobi_dvd
#print axioms PerrinI.Grantham.jacobi_exact
