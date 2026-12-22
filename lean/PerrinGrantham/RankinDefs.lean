module

public import Mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset

def H (X : ℝ) : ℝ := Real.log X

def v (X : ℝ) : ℝ := Real.log (H X)

def u (X : ℝ) : ℝ := Real.log (v X)

def eta (X : ℝ) : ℝ :=
  (u X + Real.log (u X) / 2) / v X

def delta (a X : ℝ) : ℝ :=
  eta X / a

def tau (X : ℝ) : ℝ :=
  eta X + 1 / v X

def eulerProd (s : Finset ℕ) (a X : ℝ) : ℝ :=
  ∏ p ∈ s, (1 - (p : ℝ) ^ (-1 + delta a X))⁻¹

def multiplicityBound
    (s : Finset ℕ) (d : ℕ → ℕ)
    (C : ℕ) (K a : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b →
    ((s.filter (fun p => d p = b)).card : ℝ)
      ≤ K * (C : ℝ) ^ b.primeFactors.card *
        (b : ℝ) ^ (a - 1)

def rootBlockBound (D h C : ℕ) : Prop :=
  ∀ b t : ℕ, 0 < b → b ∣ D →
    ((Finset.Ico t (t + b) |>.filter
      (fun x => x ^ h % b = 1 % b)).card : ℝ)
      ≤ (C : ℝ) ^ b.primeFactors.card

def EulerBound (h C : ℕ) (K a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
      ∀ D : ℕ, 0 < D → (D : ℝ) ≤ X ^ h →
      ∀ s : Finset ℕ, ∀ d : ℕ → ℕ,
        (∀ p ∈ s, p.Prime ∧
          0 < d p ∧ d p ∣ D ∧
          d p ∣ p ^ h - 1) →
        multiplicityBound s d C K a →
        rootBlockBound D h C →
        eulerProd s a X ≤ Real.exp (H X ^ ε)

/-- Target (to be proved). -/
def EulerTarget : Prop := ∀ (h C : ℕ) (K a : ℝ), 2 ≤ h → 1 ≤ C → 1 ≤ K → 3 / 2 ≤ a → a ≤ 2 → EulerBound h C K a

end PerrinI.Rankin

end
