module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Grantham's Frobenius probable prime test (Grantham 2001, §3), and its local consequence

All computations are in `(ZMod n)[X]`. `F` is a *gcmd* (greatest common monic divisor) of `g₁, g₂` when it is monic and
generates the same ideal (Grantham, before Prop. 3.2). The algorithm's outputs are unique when they exist
(`IsGcmd.unique`), so the test can be stated as the existence of its outputs.

Local consequence: if `n` passes the factorization step and `p ∣ n`, every nonzero root `β` of `f` in a field of
characteristic `p` satisfies `β ^ (n ^ i) = β` for some `1 ≤ i ≤ deg f`; hence `orderOf β ∣ n ^ h - 1` and
`orderOf β ∣ p ^ h - 1` for any `h` divisible by `1, …, deg f`.
-/

namespace PerrinI.Grantham

open Polynomial Finset

/-- Grantham 2001, §3: `F` is the greatest common monic divisor of `g₁, g₂`. -/
def IsGcmd {R : Type*} [CommRing R] (F g₁ g₂ : R[X]) : Prop :=
  F.Monic ∧ Ideal.span ({g₁, g₂} : Set R[X]) = Ideal.span {F}

/-- A gcmd is unique (so the existential form of the test below is the algorithm). -/
theorem IsGcmd.unique {R : Type*} [CommRing R] [Nontrivial R] {F F' g₁ g₂ : R[X]}
    (h : IsGcmd F g₁ g₂) (h' : IsGcmd F' g₁ g₂) : F = F' := by
  have e : Ideal.span ({F} : Set R[X]) = Ideal.span {F'} := h.2.symm.trans h'.2
  have d1 : F ∣ F' := Ideal.mem_span_singleton.mp (e ▸ Ideal.mem_span_singleton_self F')
  have d2 : F' ∣ F := Ideal.mem_span_singleton.mp (e.symm ▸ Ideal.mem_span_singleton_self F)
  obtain ⟨u, hu⟩ := d1
  obtain ⟨w, hw⟩ := d2
  have huw : u * w = 1 := by
    have h0 : F * (u * w - 1) = 0 := by
      have : F = F * (u * w) := by rw [← mul_assoc, ← hu, ← hw]
      calc F * (u * w - 1) = F * (u * w) - F := by ring
        _ = 0 := by rw [← this, sub_self]
    exact sub_eq_zero.mp ((h.1.mul_right_eq_zero_iff).mp h0)
  have hu0 : u ≠ 0 := by rintro rfl; simp at huw
  have hw0 : w ≠ 0 := by rintro rfl; simp at huw
  have hd1 : F'.natDegree = F.natDegree + u.natDegree := by rw [hu]; exact h.1.natDegree_mul' hu0
  have hd2 : F.natDegree = F'.natDegree + w.natDegree := by rw [hw]; exact h'.1.natDegree_mul' hw0
  have hu_deg : u.natDegree = 0 := by omega
  have huC : u = C (u.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
  have hc : u.coeff 0 = 1 := by
    have hlead : F'.coeff F'.natDegree = 1 := h'.1
    rw [hd1, hu_deg, add_zero, hu, huC, coeff_mul_C] at hlead
    have : F.coeff F.natDegree = 1 := h.1
    rw [this, one_mul] at hlead
    exact hlead
  rw [hu, huC, hc, map_one, mul_one]

/-- The factorization step: `f₀ = f mod n`, `Fᵢ = gcmd(X^{nⁱ} - X, f_{i-1})`, `fᵢ = f_{i-1} / Fᵢ`, and `f_d = 1`. -/
def FactorizationStep (f : ℤ[X]) (n : ℕ) (F fs : ℕ → (ZMod n)[X]) : Prop :=
  fs 0 = f.map (Int.castRingHom (ZMod n)) ∧
  (∀ i, 1 ≤ i → i ≤ f.natDegree →
    IsGcmd (F i) (X ^ (n ^ i) - X) (fs (i - 1)) ∧ fs i = fs (i - 1) /ₘ F i) ∧
  fs f.natDegree = 1

/-- The Frobenius step: `Fᵢ(X^n) ≡ 0 (mod Fᵢ)` for `2 ≤ i ≤ d`. -/
def FrobeniusStep (f : ℤ[X]) (n : ℕ) (F : ℕ → (ZMod n)[X]) : Prop :=
  ∀ i, 2 ≤ i → i ≤ f.natDegree → (F i).comp (X ^ n) %ₘ F i = 0

/-- The Jacobi step: `(-1)^S = (Δ/n)` with `S = Σ_{2 ∣ i} deg Fᵢ / i`. -/
def JacobiStep (f : ℤ[X]) (n : ℕ) (F : ℕ → (ZMod n)[X]) : Prop :=
  (-1 : ℤ) ^ (∑ i ∈ Icc 1 f.natDegree with Even i, (F i).natDegree / i) = jacobiSym f.discr n

/-- **Frobenius probable prime with respect to `f`** (Grantham 2001, §3). -/
def FrobeniusProbablePrime (f : ℤ[X]) (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ Int.gcd n (f.eval 0 * f.discr) = 1 ∧
  ∃ F fs : ℕ → (ZMod n)[X], FactorizationStep f n F fs ∧ FrobeniusStep f n F ∧ JacobiStep f n F

/-- **Frobenius pseudoprime**: a composite Frobenius probable prime. -/
def FrobeniusPseudoprime (f : ℤ[X]) (n : ℕ) : Prop :=
  FrobeniusProbablePrime f n ∧ ¬ n.Prime

/-- The weaker class used by the counting theorem: initial coprimality and the factorization step only. -/
def PassesFactorization (f : ℤ[X]) (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ Int.gcd n (f.eval 0 * f.discr) = 1 ∧
  ∃ F fs : ℕ → (ZMod n)[X], FactorizationStep f n F fs

theorem passesFactorization_of_probablePrime (f : ℤ[X]) (n : ℕ) (h : FrobeniusProbablePrime f n) :
    PassesFactorization f n := by
  obtain ⟨h1, h2, h3, F, fs, hF, _, _⟩ := h
  exact ⟨h1, h2, h3, F, fs, hF⟩

/-- The factorization step splits `f mod n` as `∏ Fᵢ`. -/
theorem prod_of_factorization (f : ℤ[X]) (n : ℕ) (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs) :
    f.map (Int.castRingHom (ZMod n)) = ∏ i ∈ range f.natDegree, F (i + 1) := by
  obtain ⟨h0, hstep, hd⟩ := hF
  have key : ∀ k, k ≤ f.natDegree → fs 0 = (∏ i ∈ range k, F (i + 1)) * fs k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      obtain ⟨⟨hmon, hspan⟩, hdiv⟩ := hstep (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hspan hdiv
      have hmem : fs k ∈ Ideal.span ({F (k + 1)} : Set (ZMod n)[X]) := by
        rw [← hspan]; exact Ideal.subset_span (by simp)
      have hdvd : F (k + 1) ∣ fs k := Ideal.mem_span_singleton.mp hmem
      have hsplit : fs k = F (k + 1) * fs (k + 1) := by
        rw [hdiv]
        have := modByMonic_add_div (fs k) (F (k + 1))
        rw [(modByMonic_eq_zero_iff_dvd hmon).mpr hdvd, zero_add] at this
        exact this.symm
      rw [ih (by omega), hsplit, prod_range_succ]; ring
  have := key f.natDegree le_rfl
  rw [hd, mul_one] at this
  rw [← h0, this]

/-- Each `Fᵢ` divides `X^{nⁱ} - X`. -/
theorem dvd_of_factorization (f : ℤ[X]) (n : ℕ) (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs)
    (i : ℕ) (hi1 : 1 ≤ i) (hid : i ≤ f.natDegree) : F i ∣ X ^ (n ^ i) - X := by
  obtain ⟨⟨_, hspan⟩, _⟩ := hF.2.1 i hi1 hid
  have hmem : (X ^ (n ^ i) - X : (ZMod n)[X]) ∈ Ideal.span ({F i} : Set (ZMod n)[X]) := by
    rw [← hspan]; exact Ideal.subset_span (by simp)
  exact Ideal.mem_span_singleton.mp hmem

/-- **Local consequence of the factorization step.** -/
theorem root_returns_of_factorization (f : ℤ[X]) (n p : ℕ) (hpn : p ∣ n)
    (F fs : ℕ → (ZMod n)[X]) (hF : FactorizationStep f n F fs)
    {K : Type*} [Field K] [CharP K p] (β : K) (hβ : (f.map (Int.castRingHom K)).eval β = 0) :
    ∃ i, 1 ≤ i ∧ i ≤ f.natDegree ∧ β ^ (n ^ i) = β := by
  let ψ : ZMod n →+* K := ZMod.castHom hpn K
  have hmap : (f.map (Int.castRingHom (ZMod n))).map ψ = f.map (Int.castRingHom K) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  have hprod := congrArg (fun q => (q.map ψ).eval β) (prod_of_factorization f n F fs hF)
  rw [hmap, hβ, Polynomial.map_prod, eval_prod] at hprod
  obtain ⟨j, hj, hj0⟩ := prod_eq_zero_iff.mp hprod.symm
  rw [mem_range] at hj
  refine ⟨j + 1, by omega, by omega, ?_⟩
  obtain ⟨q, hq⟩ := dvd_of_factorization f n F fs hF (j + 1) (by omega) (by omega)
  have := congrArg (fun r => (r.map ψ).eval β) hq
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X,
    Polynomial.map_mul, eval_mul] at this
  rw [hj0, zero_mul] at this
  exact sub_eq_zero.mp this

theorem orderOf_dvd_pow_sub_one_of_pow_eq {K : Type*} [Field K] (β : K) (hβ0 : β ≠ 0) (m i h : ℕ)
    (hm : 1 ≤ m) (hi : i ∣ h) (hpow : β ^ (m ^ i) = β) : orderOf β ∣ m ^ h - 1 := by
  have h1 : 1 ≤ m ^ i := Nat.one_le_pow _ _ hm
  have e : β ^ (m ^ i - 1) = 1 := by
    have : β ^ (m ^ i - 1) * β = 1 * β := by rw [← pow_succ, Nat.sub_add_cancel h1, hpow, one_mul]
    exact mul_right_cancel₀ hβ0 this
  have d1 : orderOf β ∣ m ^ i - 1 := orderOf_dvd_of_pow_eq_one e
  obtain ⟨c, rfl⟩ := hi
  have d2 : m ^ i - 1 ∣ m ^ (i * c) - 1 := by
    rw [pow_mul]
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (m ^ i) 1 c
  exact d1.trans d2

/-- Frobenius maps roots of `f` to roots of `f`. -/
theorem root_pow_char (f : ℤ[X]) (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p] (r : K)
    (hr : (f.map (Int.castRingHom K)).eval r = 0) : (f.map (Int.castRingHom K)).eval (r ^ p) = 0 := by
  have h := Polynomial.hom_eval₂ f (Int.castRingHom K) (frobenius K p) r
  rw [show (frobenius K p).comp (Int.castRingHom K) = Int.castRingHom K from RingHom.ext_int _ _] at h
  rw [eval_map] at hr ⊢
  simp only [frobenius_def] at h
  rw [← h, hr, zero_pow (Fact.out : p.Prime).ne_zero]

/-- **Frobenius returns**: a root of `f` in a field of characteristic `p` satisfies `β^{p^k} = β` for some
`1 ≤ k ≤ deg f` (pigeonhole on the roots). -/
theorem root_frobenius_returns (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (β : K) (hβ : (f.map (Int.castRingHom K)).eval β = 0) :
    ∃ k, 1 ≤ k ∧ k ≤ f.natDegree ∧ β ^ (p ^ k) = β := by
  classical
  set g := f.map (Int.castRingHom K) with hg
  have hg0 : g ≠ 0 := (hf.map (Int.castRingHom K)).ne_zero
  have hgd : g.natDegree = f.natDegree := hf.natDegree_map _
  have hroots : ∀ j, g.eval (β ^ (p ^ j)) = 0 := by
    intro j
    induction j with
    | zero => simpa using hβ
    | succ j ih =>
      rw [pow_succ, pow_mul]
      exact root_pow_char f p _ ih
  set R := g.roots.toFinset
  have hmaps : ∀ j ∈ range (f.natDegree + 1), β ^ (p ^ j) ∈ R := by
    intro j _
    rw [Multiset.mem_toFinset, mem_roots hg0]
    exact hroots j
  have hcard : R.card < (range (f.natDegree + 1)).card := by
    rw [card_range]
    have : R.card ≤ f.natDegree := by
      rw [← hgd]; exact (Multiset.toFinset_card_le g.roots).trans (card_roots' g)
    omega
  obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [mem_range] at hj1 hj2
  -- WLOG j1 < j2
  have hinj : ∀ j : ℕ, Function.Injective (fun x : K => x ^ (p ^ j)) := by
    intro j
    have : (fun x : K => x ^ (p ^ j)) = (iterateFrobenius K p j) := by
      ext x; rw [iterateFrobenius_def]
    rw [this]; exact (iterateFrobenius K p j).injective
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j2 - j1, by omega, by omega, ?_⟩
    apply hinj j1
    simp only
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  · refine ⟨j1 - j2, by omega, by omega, ?_⟩
    apply hinj j2
    simp only
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact heq

end PerrinI.Grantham

#print axioms PerrinI.Grantham.IsGcmd.unique
#print axioms PerrinI.Grantham.prod_of_factorization
#print axioms PerrinI.Grantham.root_returns_of_factorization
#print axioms PerrinI.Grantham.orderOf_dvd_pow_sub_one_of_pow_eq
#print axioms PerrinI.Grantham.root_frobenius_returns

-- Sanity check of Mathlib's discriminant against the classical value for Perrin's cubic.
open Polynomial in
example : (X ^ 3 - X - 1 : ℤ[X]).discr = -23 := by
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree!)]
  simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  norm_num
