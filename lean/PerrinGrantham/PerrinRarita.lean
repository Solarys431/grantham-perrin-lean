module

public import PerrinGrantham.MasterFinal
public import PerrinGrantham.FirmaPerrin

@[expose] public section

set_option autoImplicit false

namespace PerrinI

theorem perrin_signatureI_rarity :
    ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
      ∀ N : Finset ℕ,
        (∀ n ∈ N,
          PerrinSignatureI n ∧ (n : ℝ) ≤ X) →
        (N.card : ℝ) ≤ Rankin.rate (3 / 2) X :=
  perrin_signatureI_rarity_of_master
    Rankin.master_target_proved

end PerrinI

#print axioms PerrinI.perrin_signatureI_rarity

