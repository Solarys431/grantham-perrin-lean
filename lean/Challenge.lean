module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# Counting Frobenius pseudoprimes

This statement file imports only Mathlib. The project that proves these statements
is not a dependency. The six proof holes at the end are for Comparator only.
All logarithms are natural. The threshold may depend on the fixed polynomial.
-/

namespace PerrinI.Grantham
open Polynomial Finset

/-- Grantham 2001, §3: `F` is the greatest common monic divisor of `g₁, g₂`. -/
def IsGcmd {R : Type*} [CommRing R] (F g₁ g₂ : R[X]) : Prop :=
  F.Monic ∧ Ideal.span ({g₁, g₂} : Set R[X]) = Ideal.span {F}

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

end PerrinI.Grantham

namespace PerrinI

/-- The Perrin sequence. -/
def P : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => P (n + 1) + P n

/-- Negative-index Perrin sequence: Q k is A(-k), valued in the integers. -/
def Q : ℕ → ℤ
  | 0 => 3
  | 1 => -1
  | 2 => 1
  | k + 3 => Q k - Q (k + 2)

/-- **Acceptable signature of type I** (Definition in the note, after Arno and Grantham): `n` odd composite,
`(-23/n) = 1`, and `(A(-n-1), A(-n), A(-n+1), A(n-1), A(n), A(n+1)) ≡ (0, -1, D', D, 0, -1) (mod n)` for some
`D, D'` with `D + D' ≡ -3` and `(D' - D)^2 ≡ -23 (mod n)`. Here `A(k) = P k` and `A(-k) = Q k`. -/
def PerrinSignatureI (n : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ jacobiSym (-23) n = 1 ∧
  ∃ D D' : ℤ,
    (n : ℤ) ∣ Q (n + 1) ∧ (n : ℤ) ∣ Q n + 1 ∧ (n : ℤ) ∣ Q (n - 1) - D' ∧
    (n : ℤ) ∣ (P (n - 1) : ℤ) - D ∧ (n : ℤ) ∣ (P n : ℤ) ∧ (n : ℤ) ∣ (P (n + 1) : ℤ) + 1 ∧
    (n : ℤ) ∣ D + D' + 3 ∧ (n : ℤ) ∣ (D' - D) ^ 2 + 23

end PerrinI

noncomputable section
namespace PerrinI.Rankin

/-- Natural logarithm of the counting parameter. -/
def H (X : ℝ) : ℝ := Real.log X

/-- Second iterated logarithm. -/
def v (X : ℝ) : ℝ := Real.log (H X)

/-- Third iterated logarithm. -/
def u (X : ℝ) : ℝ := Real.log (v X)

/-- R_a(X) from the manuscript; a controls the saving in the exponent. -/
def rate (a X : ℝ) : ℝ :=
  X * Real.exp
    (-(H X / (a * v X) *
      (u X + Real.log (u X) / 3)))

end PerrinI.Rankin
end

namespace GranthamPerrinAudit

open Polynomial PerrinI PerrinI.Grantham

open Classical in
/-- Theorem 1. Count odd composites for one fixed monic integral polynomial.
The product of cyclotomic polynomials allows repetitions and the empty product.
The middle count retains only the initial checks and factorization step. -/
theorem fixed_polynomial (f : ℤ[X]) (hf : f.Monic)
    (hnc : ¬ ∃ s : Multiset ℕ, f = (s.map (fun k => cyclotomic k ℤ)).prod) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      let I := Finset.Icc 1 ⌊X⌋₊
      let F := I.filter (fun n => FrobeniusPseudoprime f n)
      let A := I.filter (fun n => PassesFactorization f n ∧ ¬ n.Prime)
      (F.card : ℝ) ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ Rankin.rate 2 X ∧
        Rankin.rate 2 X < X ^ (1 - Real.log (Real.log (Real.log X)) /
          (2 * Real.log (Real.log X))) := by
  sorry

/-- Theorem 2. Bound every finite set of odd composites of acceptable
Perrin signature I below X (inclusive), without a quadratic-form filter.
This is an upper bound only; it does not assert existence or nonexistence. -/
theorem perrin_signature_I :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
      ∀ N : Finset ℕ,
        (∀ n ∈ N,
          PerrinSignatureI n ∧ (n : ℝ) ≤ X) →
        (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  sorry

/-- The order is exact on each of the three distinct roots. The power may vary with p. -/
def exactPrimes (d : ℕ) : Set ℕ := {p : ℕ | Nat.Prime p ∧
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K) (w : ℕ),
    x^3 = x+1 ∧ y^3 = y+1 ∧ z^3 = z+1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x^w = y ∧ y^w = z ∧ z^w = x ∧ orderOf x = d ∧ orderOf y = d ∧ orderOf z = d}

theorem sharp_count (d : ℕ) :
    (exactPrimes d).Finite ∧
    ((exactPrimes d).ncard : ℝ) ≤
      (2:ℝ)^((d.primeFactors.filter (fun q => q % 3 = 1)).card - 1) *
        ((d.sqrt : ℝ)*Real.log 2) / Real.log d.sqrt := by
  sorry

theorem excluded_91 : exactPrimes 91 = ∅ := by
  sorry

theorem positive_13 : 3 ∈ exactPrimes 13 := by
  sorry

theorem constant_one (d : ℕ) (hd : 0 < d) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ∈ exactPrimes d) :
    (S.card : ℝ) ≤ (3:ℝ)^d.primeFactors.card * Real.sqrt d := by
  sorry

end GranthamPerrinAudit
