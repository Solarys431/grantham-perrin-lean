module

public import PerrinGrantham.FirmaCiclo

@[expose] public section

set_option autoImplicit false

/-!
# From the Perrin signature I (as defined in the note) to cycle composites

* `Q k = A(-k)` is the Perrin sequence run backwards; `Q_power_sum`: `Q k = (yz)^k + (zx)^k + (xy)^k`.
* `exists_three_roots`: for a prime `p ≠ 23` there is a field of characteristic `p` with three distinct roots.
* `cycle_of_signature_mod_p`: the congruences of the signature force a 3-cycle (Astra's derangement argument).
* `signatureI_cycleComposite`: every `n` with an acceptable signature of type I is a cycle composite.
-/

namespace PerrinI

open Polynomial

section Field

variable {K : Type*} [Field K]

theorem pair_cubic (a b c : K) (ha : a ^ 3 = a + 1) (h : a * b * c = 1) :
    (b * c) ^ 3 = 1 - (b * c) ^ 2 := by
  have hw : b * c = a ^ 2 - 1 := by linear_combination (-(b * c)) * ha + (a ^ 2 - 1) * h
  rw [hw]
  linear_combination (a ^ 3 - a + 1) * ha

theorem Q_power_sum (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ k : ℕ, (Q k : K) = (y * z) ^ k + (z * x) ^ k + (x * y) ^ k
  | 0 => by norm_num [Q]
  | 1 => by
      obtain ⟨_, he2⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
      simp only [Q, pow_one]; push_cast; linear_combination -he2
  | 2 => by
      obtain ⟨hs, _⟩ := vieta_from_roots x y z hx hy hz hxy hxz hyz
      obtain ⟨he3, he2⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
      simp only [Q]; push_cast
      linear_combination (-(x * y + y * z + z * x - 1)) * he2 + 2 * x * y * z * hs
  | k + 3 => by
      obtain ⟨he3, _⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
      have h1 := pair_cubic x y z hx he3
      have h2 := pair_cubic y z x hy (by linear_combination he3)
      have h3 := pair_cubic z x y hz (by linear_combination he3)
      have ih0 := Q_power_sum x y z hx hy hz hxy hxz hyz k
      have ih2 := Q_power_sum x y z hx hy hz hxy hxz hyz (k + 2)
      rw [Q_succ3]; push_cast; rw [ih0, ih2]
      linear_combination -((y * z) ^ k * h1 + (z * x) ^ k * h2 + (x * y) ^ k * h3)

/-- **Local cycle from the signature.** With `u = x^(m+1)` etc.: `P(m+1) = 0`, `Q(m+1) = -1` and
`P(m) ≠ Q(m)` force `t ↦ t^(m+1)` to be a 3-cycle of the roots. -/
theorem cycle_of_signature_mod_p (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (m : ℕ)
    (hP : x ^ (m + 1) + y ^ (m + 1) + z ^ (m + 1) = 0)
    (hQ : (y * z) ^ (m + 1) + (z * x) ^ (m + 1) + (x * y) ^ (m + 1) = -1)
    (hD : (x ^ m + y ^ m + z ^ m) - ((y * z) ^ m + (z * x) ^ m + (x * y) ^ m) ≠ 0) :
    (x ^ (m + 1) = y ∧ y ^ (m + 1) = z ∧ z ^ (m + 1) = x) ∨
    (x ^ (m + 1) = z ∧ y ^ (m + 1) = x ∧ z ^ (m + 1) = y) := by
  obtain ⟨hs, _⟩ := vieta_from_roots x y z hx hy hz hxy hxz hyz
  obtain ⟨he3, he2⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
  apply cycle_of_symmetric_data x y z
  · linear_combination hP - hs
  · have e : x ^ (m + 1) * y ^ (m + 1) + y ^ (m + 1) * z ^ (m + 1) + z ^ (m + 1) * x ^ (m + 1) =
        (y * z) ^ (m + 1) + (z * x) ^ (m + 1) + (x * y) ^ (m + 1) := by
      simp only [mul_pow]; ring
    rw [e, hQ, he2]
  · rw [← mul_pow, ← mul_pow, he3, one_pow]
  · have key := trace_difference_product x y z (x ^ (m + 1)) (y ^ (m + 1)) (z ^ (m + 1)) he3
      (by rw [← mul_pow, ← mul_pow, he3, one_pow])
    have e : (x ^ (m + 1) * y * z + y ^ (m + 1) * x * z + z ^ (m + 1) * x * y) -
        (x * (y ^ (m + 1) * z ^ (m + 1)) + y * (x ^ (m + 1) * z ^ (m + 1)) + z * (x ^ (m + 1) * y ^ (m + 1))) =
        (x * y * z) * ((x ^ m + y ^ m + z ^ m) - ((y * z) ^ m + (z * x) ^ m + (x * y) ^ m)) := by
      simp only [mul_pow, pow_succ]; ring
    have e' : (x ^ (m + 1) * y * z + y ^ (m + 1) * x * z + z ^ (m + 1) * x * y) -
        (x * y ^ (m + 1) * z ^ (m + 1) + y * x ^ (m + 1) * z ^ (m + 1) + z * x ^ (m + 1) * y ^ (m + 1)) =
        (x * y * z) * ((x ^ m + y ^ m + z ^ m) - ((y * z) ^ m + (z * x) ^ m + (x * y) ^ m)) := by
      rw [← e]; ring
    rw [key]
    first
      | (rw [e', he3, one_mul]; exact hD)
      | (rw [e, he3, one_mul]; exact hD)

end Field

/-- For a prime `p ≠ 23` some field of characteristic `p` contains three distinct roots of `T³ - T - 1`. -/
theorem exists_three_roots (p : ℕ) (hp : p.Prime) (h23 : p ≠ 23) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K),
      x ^ 3 = x + 1 ∧ y ^ 3 = y + 1 ∧ z ^ 3 = z + 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, ?_⟩
  set L := AlgebraicClosure (ZMod p)
  have h23L : (23 : L) ≠ 0 := by
    intro h
    have h' : ((23 : ℕ) : L) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff L p] at h'
    exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h')
  have hdeg3 : (X ^ 3 - X - 1 : L[X]).degree = 3 := by compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 3 - X - 1 : L[X]) (by rw [hdeg3]; exact ne_of_gt (by decide))
  have hx3 : x ^ 3 = x + 1 := by
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] at hx
    linear_combination hx
  have hdeg2 : (X ^ 2 + C x * X + C (x ^ 2 - 1) : L[X]).degree = 2 := by compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ 2 + C x * X + C (x ^ 2 - 1) : L[X])
    (by rw [hdeg2]; exact ne_of_gt (by decide))
  have hg : y ^ 2 + x * y + (x ^ 2 - 1) = 0 := by
    simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
    linear_combination hy
  have hy3 : y ^ 3 = y + 1 := by linear_combination (y - x) * hg + hx3
  refine ⟨x, y, -x - y, hx3, hy3, ?_, ?_, ?_, ?_⟩
  · linear_combination hx3 - (2 * x + y) * hg
  · intro h
    subst h
    exact h23L (by linear_combination (18 * x - 27) * hx3 + (-6 * x ^ 2 + 9 * x + 4) * hg)
  · intro h
    exact h23L (by linear_combination (18 * x - 27) * hx3 + (-6 * x ^ 2 + 9 * x + 4) * (hg - (y - x) * h))
  · intro h
    exact h23L (by linear_combination (18 * y - 27) * hy3 + (-6 * y ^ 2 + 9 * y + 4) * (hg - (x - y) * h))

/-- **Acceptable signature of type I** (Definition in the note, after Arno and Grantham): `n` odd composite,
`(-23/n) = 1`, and `(A(-n-1), A(-n), A(-n+1), A(n-1), A(n), A(n+1)) ≡ (0, -1, D', D, 0, -1) (mod n)` for some
`D, D'` with `D + D' ≡ -3` and `(D' - D)^2 ≡ -23 (mod n)`. Here `A(k) = P k` and `A(-k) = Q k`. -/
def PerrinSignatureI (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ jacobiSym (-23) n = 1 ∧
  ∃ D D' : ℤ,
    (n : ℤ) ∣ Q (n + 1) ∧ (n : ℤ) ∣ Q n + 1 ∧ (n : ℤ) ∣ Q (n - 1) - D' ∧
    (n : ℤ) ∣ (P (n - 1) : ℤ) - D ∧ (n : ℤ) ∣ (P n : ℤ) ∧ (n : ℤ) ∣ (P (n + 1) : ℤ) + 1 ∧
    (n : ℤ) ∣ D + D' + 3 ∧ (n : ℤ) ∣ (D' - D) ^ 2 + 23

theorem not_23_dvd_of_jacobi (n : ℕ) (hn : n ≠ 0) (h : jacobiSym (-23) n = 1) : ¬ 23 ∣ n := by
  intro h23
  have hz : jacobiSym (-23) n = 0 := by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hn, fun hg => ?_⟩
    have hc : IsCoprime (-23 : ℤ) n := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have hu := hc.isUnit_of_dvd' (by norm_num : (23 : ℤ) ∣ -23) (by exact_mod_cast h23 : (23 : ℤ) ∣ (n : ℤ))
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> norm_num at h1
  rw [hz] at h
  exact absurd h (by norm_num)

/-- **Signature I gives cycle composites.** -/
theorem signatureI_cycleComposite (n : ℕ) (h : PerrinSignatureI n) : CycleComposite n := by
  obtain ⟨_, h1, hnp, hjac, D, D', _, hQ0, hQm, hPm, hP0, _, _, hsq⟩ := h
  refine ⟨h1, hnp, fun p hp => ?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have h23 : p ≠ 23 := by
    rintro rfl
    exact not_23_dvd_of_jacobi n (by omega) hjac hpn
  obtain ⟨K, iK, cK, x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := exists_three_roots p hpr h23
  have h23K : (23 : K) ≠ 0 := by
    intro h
    have h' : ((23 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at h'
    exact h23 ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num)).mp h')
  have hpz : ∀ a : ℤ, (n : ℤ) ∣ a → (a : K) = 0 := fun a ha =>
    (CharP.intCast_eq_zero_iff K p a).mpr ((Int.natCast_dvd_natCast.mpr hpn).trans ha)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hQm hPm
  have eP0 : (((P (m + 1) : ℕ) : ℤ) : K) = 0 := hpz _ hP0
  have eQ0 : ((Q (m + 1) + 1 : ℤ) : K) = 0 := hpz _ hQ0
  have eQm : ((Q m - D' : ℤ) : K) = 0 := hpz _ hQm
  have ePm : (((P m : ℕ) : ℤ) - D : K) = 0 := by exact_mod_cast hpz _ hPm
  have esq : (((D' - D) ^ 2 + 23 : ℤ) : K) = 0 := hpz _ hsq
  push_cast at eP0 eQ0 eQm ePm esq
  rw [perrin_power_sum x y z hx hy hz hxy hxz hyz] at eP0 ePm
  rw [Q_power_sum x y z hx hy hz hxy hxz hyz] at eQ0 eQm
  have hD : (x ^ m + y ^ m + z ^ m) - ((y * z) ^ m + (z * x) ^ m + (x * y) ^ m) ≠ 0 := by
    intro h0
    exact h23K (by linear_combination esq - ((D' : K) - D) * (ePm - eQm - h0))
  rcases cycle_of_signature_mod_p x y z hx hy hz hxy hxz hyz m eP0 (by linear_combination eQ0) hD with
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact ⟨K, iK, cK, x, y, z, hx, hy, hz, hxy, hxz, hyz, e1, e2, e3⟩
  · exact ⟨K, iK, cK, x, z, y, hx, hz, hy, hxz, hxy, hyz.symm, e1, e3, e2⟩

/-- **Rarity of Perrin signature I composites, conditional on the master lemma.** -/
theorem perrin_signatureI_rarity_of_master (hM : Rankin.MasterTarget) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, PerrinSignatureI n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  obtain ⟨X₀, hX₀, hall⟩ := perrin_rarity_of_master hM
  exact ⟨X₀, hX₀, fun X hX N hN =>
    hall X hX N (fun n hn => ⟨signatureI_cycleComposite n (hN n hn).1, (hN n hn).2⟩)⟩


/-- Sanity check of the definition (not of the theorem): the I-primes 3 and 13 satisfy every clause of
`PerrinSignatureI` except compositeness, with `(D, D') = (P(n-1), Q(n-1))`. -/
theorem signature_clauses_three :
    Odd 3 ∧ 1 < 3 ∧ jacobiSym (-23) 3 = 1 ∧
    (3 : ℤ) ∣ Q 4 ∧ (3 : ℤ) ∣ Q 3 + 1 ∧ (3 : ℤ) ∣ Q 2 - 1 ∧ (3 : ℤ) ∣ (P 2 : ℤ) - 2 ∧
    (3 : ℤ) ∣ (P 3 : ℤ) ∧ (3 : ℤ) ∣ (P 4 : ℤ) + 1 ∧ (3 : ℤ) ∣ 2 + 1 + 3 ∧ (3 : ℤ) ∣ (1 - 2) ^ 2 + 23 := by
  refine ⟨by decide, by decide, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Q, P]

theorem signature_clauses_thirteen :
    Odd 13 ∧ jacobiSym (-23) 13 = 1 ∧
    (13 : ℤ) ∣ Q 14 ∧ (13 : ℤ) ∣ Q 13 + 1 ∧ (13 : ℤ) ∣ (P 13 : ℤ) ∧ (13 : ℤ) ∣ (P 14 : ℤ) + 1 ∧
    (13 : ℤ) ∣ (P 12 : ℤ) + Q 12 + 3 ∧ (13 : ℤ) ∣ (Q 12 - (P 12 : ℤ)) ^ 2 + 23 := by
  refine ⟨by decide, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [Q, P]

end PerrinI

#print axioms PerrinI.signature_clauses_three
#print axioms PerrinI.signature_clauses_thirteen
#print axioms PerrinI.Q_power_sum
#print axioms PerrinI.cycle_of_signature_mod_p
#print axioms PerrinI.exists_three_roots
#print axioms PerrinI.signatureI_cycleComposite
#print axioms PerrinI.perrin_signatureI_rarity_of_master
