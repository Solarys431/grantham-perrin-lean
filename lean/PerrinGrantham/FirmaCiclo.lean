module

public import PerrinGrantham.ApplicazionePerrin

@[expose] public section

set_option autoImplicit false

namespace PerrinI


theorem Q_succ3 (k : ℕ) :
    Q (k + 3) = Q k - Q (k + 2) := rfl




section Field

variable {K : Type*} [Field K]

theorem trace_difference_product
    (x y z u v w : K)
    (hxyz : x * y * z = 1)
    (huvw : u * v * w = 1) :
    (u - x) * (v - y) * (w - z) =
      (u * y * z + v * x * z + w * x * y) -
      (x * v * w + y * u * w + z * u * v) := by
  linear_combination huvw - hxyz

theorem other_two_roots
    (x y z b c : K)
    (hs : x + b + c = x + y + z)
    (hp : x * b + b * c + c * x =
      x * y + y * z + z * x) :
    (b = y ∧ c = z) ∨ (b = z ∧ c = y) := by
  have hs' : b + c = y + z := by
    linear_combination hs
  have hp' : b * c = y * z := by
    linear_combination hp - x * hs'
  have hf : (b - y) * (b - z) = 0 := by
    linear_combination b * hs' - hp'
  rcases mul_eq_zero.mp hf with h | h
  · have hb := sub_eq_zero.mp h
    exact Or.inl ⟨hb,
      by linear_combination hs' - hb⟩
  · have hb := sub_eq_zero.mp h
    exact Or.inr ⟨hb,
      by linear_combination hs' - hb⟩

theorem cycle_of_symmetric_data
    (x y z u v w : K)
    (hs : u + v + w = x + y + z)
    (hp : u * v + v * w + w * u =
      x * y + y * z + z * x)
    (ht : u * v * w = x * y * z)
    (hne : (u - x) * (v - y) * (w - z) ≠ 0) :
    (u = y ∧ v = z ∧ w = x) ∨
    (u = z ∧ v = x ∧ w = y) := by
  have hf : (u - x) * (u - y) * (u - z) = 0 := by
    linear_combination u ^ 2 * hs - u * hp + ht

  simp only [mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (hu | hu) | hu

  · subst u
    exact (hne (by ring)).elim

  · subst u
    rcases other_two_roots y x z v w
      (by linear_combination hs)
      (by linear_combination hp) with
      ⟨hv, hw⟩ | ⟨hv, hw⟩
    · subst v
      subst w
      exact (hne (by ring)).elim
    · exact Or.inl ⟨rfl, hv, hw⟩

  · subst u
    rcases other_two_roots z x y v w
      (by linear_combination hs)
      (by linear_combination hp) with
      ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inr ⟨rfl, hv, hw⟩
    · subst v
      subst w
      exact (hne (by ring)).elim

end Field

end PerrinI

#print axioms PerrinI.Q_succ3
#print axioms PerrinI.trace_difference_product
#print axioms PerrinI.other_two_roots
#print axioms PerrinI.cycle_of_symmetric_data
