module

public import PerrinGrantham.PontePerrin

@[expose] public section

set_option autoImplicit false

namespace PerrinI

def TracePeriod (p m : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ 2 →
    (p : ℤ) ∣ (P (m + i) : ℤ) - P i

section Field

variable {K : Type*} [Field K]

theorem isolate_first_root
    (x y z A B C : K)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (h0 : A + B + C = 0)
    (h1 : x * A + y * B + z * C = 0)
    (h2 : x ^ 2 * A + y ^ 2 * B + z ^ 2 * C = 0) :
    A = 0 := by
  have he : (x - y) * (x - z) * A = 0 := by
    linear_combination h2 - (y + z) * h1 + y * z * h0
  exact (mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hxy)
      (sub_ne_zero.mpr hxz))

theorem tracePeriod_of_powers
    (p m : ℕ) [CharP K p]
    (x y z : K)
    (hx : x ^ 3 = x + 1)
    (hy : y ^ 3 = y + 1)
    (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxm : x ^ m = 1)
    (hym : y ^ m = 1)
    (hzm : z ^ m = 1) :
    TracePeriod p m := by
  intro i _
  apply (CharP.intCast_eq_zero_iff K p _).mp
  push_cast
  rw [perrin_power_sum x y z hx hy hz hxy hxz hyz,
      perrin_power_sum x y z hx hy hz hxy hxz hyz,
      pow_add, pow_add, pow_add,
      hxm, hym, hzm]
  ring

theorem first_power_of_tracePeriod
    (p m : ℕ) [CharP K p]
    (x y z : K)
    (hx : x ^ 3 = x + 1)
    (hy : y ^ 3 = y + 1)
    (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : TracePeriod p m) :
    x ^ m = 1 := by
  have hd : ∀ i : ℕ, i ≤ 2 →
      x ^ i * (x ^ m - 1) +
      y ^ i * (y ^ m - 1) +
      z ^ i * (z ^ m - 1) = 0 := by
    intro i hi
    have he :=
      (CharP.intCast_eq_zero_iff K p _).mpr (ht i hi)
    push_cast at he
    rw [perrin_power_sum x y z hx hy hz hxy hxz hyz,
        perrin_power_sum x y z hx hy hz hxy hxz hyz,
        pow_add, pow_add, pow_add] at he
    linear_combination he
  apply sub_eq_zero.mp
  apply isolate_first_root x y z
    (x ^ m - 1) (y ^ m - 1) (z ^ m - 1) hxy hxz
  · simpa only [pow_zero, one_mul] using hd 0 (by decide)
  · simpa only [pow_one] using hd 1 (by decide)
  · exact hd 2 (by decide)

theorem powers_of_tracePeriod
    (p m : ℕ) [CharP K p]
    (x y z : K)
    (hx : x ^ 3 = x + 1)
    (hy : y ^ 3 = y + 1)
    (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : TracePeriod p m) :
    x ^ m = 1 ∧ y ^ m = 1 ∧ z ^ m = 1 := by
  exact ⟨
    first_power_of_tracePeriod p m x y z
      hx hy hz hxy hxz hyz ht,
    first_power_of_tracePeriod p m y x z
      hy hx hz hxy.symm hyz hxz ht,
    first_power_of_tracePeriod p m z x y
      hz hx hy hxz.symm hyz.symm hxy ht⟩

end Field

end PerrinI

#print axioms PerrinI.tracePeriod_of_powers
#print axioms PerrinI.powers_of_tracePeriod

namespace PerrinI

noncomputable def intrinsicOrder (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < m ∧ TracePeriod p m
    then Nat.find h
    else 1

theorem intrinsicOrder_spec
    (p : ℕ)
    (h : ∃ m : ℕ, 0 < m ∧ TracePeriod p m) :
    0 < intrinsicOrder p ∧
      TracePeriod p (intrinsicOrder p) := by
  classical
  unfold intrinsicOrder
  rw [dif_pos h]
  exact Nat.find_spec h

theorem intrinsicOrder_min
    (p m : ℕ)
    (hm : 0 < m)
    (ht : TracePeriod p m) :
    intrinsicOrder p ≤ m := by
  classical
  have h : ∃ j : ℕ, 0 < j ∧ TracePeriod p j :=
    ⟨m, hm, ht⟩
  unfold intrinsicOrder
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hm, ht⟩

end PerrinI

#print axioms PerrinI.isolate_first_root
#print axioms PerrinI.tracePeriod_of_powers
#print axioms PerrinI.first_power_of_tracePeriod
#print axioms PerrinI.powers_of_tracePeriod
#print axioms PerrinI.intrinsicOrder_spec
#print axioms PerrinI.intrinsicOrder_min
