module

public import PerrinGrantham.Perrin

@[expose] public section

set_option autoImplicit false

/-!
# Bridge for Perrin, local part: what a cycle of the roots forces in characteristic `p`

In a field of characteristic `p` with three distinct roots `x, y, z` of `T³ - T - 1` cycled by `t ↦ t ^ n`:
* Vieta without division: `x + y + z = 0`, `xy + yz + zx = -1`, `xyz = 1` (valid in every characteristic);
* every root of `T³ - T - 1` is one of `x, y, z`;
* Frobenius maps roots to roots and commutes with the cycle, hence `x ^ (p ^ 3) = x`;
* `x ^ (n ^ 2 + n + 1) = 1`.
-/

namespace PerrinI

section Field

variable {K : Type*} [Field K]

/-- `xyz = 1` and `xy + yz + zx = -1`, by explicit combinations (no division, any characteristic). -/
theorem vieta_prod (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x * y * z = 1 ∧ x * y + y * z + z * x = -1 := by
  obtain ⟨hs, _⟩ := vieta_from_roots x y z hx hy hz hxy hxz hyz
  have e1 : x ^ 2 + x * y + y ^ 2 = 1 := by
    have : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hxy
    · linear_combination h
  constructor
  · linear_combination (x * y) * hs - x * e1 + hx
  · linear_combination (x + y) * hs - e1

/-- Every root is one of the three. -/
theorem root_mem_three (x y z r : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hr : r ^ 3 = r + 1) : r = x ∨ r = y ∨ r = z := by
  obtain ⟨hs, _⟩ := vieta_from_roots x y z hx hy hz hxy hxz hyz
  obtain ⟨hp, he2⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
  have h : (r - x) * (r - y) * (r - z) = 0 := by
    linear_combination hr + (-(r ^ 2)) * hs + r * he2 - hp
  rcases mul_eq_zero.mp h with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · left; exact sub_eq_zero.mp h2
    · right; left; exact sub_eq_zero.mp h2
  · right; right; exact sub_eq_zero.mp h1

/-- Frobenius sends a root to a root. -/
theorem frob_root (p : ℕ) [Fact p.Prime] [CharP K p] (r : K) (hr : r ^ 3 = r + 1) :
    (r ^ p) ^ 3 = r ^ p + 1 := by
  have h1 : (r ^ p) ^ 3 = (r ^ 3) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h1, hr, add_pow_char, one_pow]

/-- **Frobenius is a power of the cycle**: `x ^ (p ^ 3) = x`. -/
theorem frob_cube (p n : ℕ) [Fact p.Prime] [CharP K p] (x y z : K) (hx : x ^ 3 = x + 1)
    (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : x ^ n = y) (hcy : y ^ n = z) (hcz : z ^ n = x) :
    x ^ (p ^ 3) = x := by
  -- φ(t) = t ^ p commutes with t ↦ t ^ n on all elements
  have comm : ∀ t : K, (t ^ p) ^ n = (t ^ n) ^ p := fun t => by rw [← pow_mul, ← pow_mul, mul_comm]
  have hxp := frob_root p x hx
  have e3 : ∀ t : K, t ^ (p ^ 3) = ((t ^ p) ^ p) ^ p := fun t => by rw [← pow_mul, ← pow_mul]; ring_nf
  rcases root_mem_three x y z (x ^ p) hx hy hz hxy hxz hyz hxp with h | h | h
  · -- φ(x) = x
    rw [e3, h, h, h]
  · -- φ(x) = y, then φ(y) = z and φ(z) = x
    have hyp : y ^ p = z := by rw [← hcx, ← comm, h, hcy]
    have hzp : z ^ p = x := by rw [← hcy, ← comm, hyp, hcz]
    rw [e3, h, hyp, hzp]
  · -- φ(x) = z, then φ(z) = y and φ(y) = x
    have hyp : y ^ p = x := by rw [← hcx, ← comm, h, hcz]
    have hzp : z ^ p = y := by rw [← hcy, ← comm, hyp, hcx]
    rw [e3, h, hzp, hyp]

/-- The cycle gives `x ^ (n ^ 2 + n + 1) = 1`. -/
theorem cycle_norm_one (n : ℕ) (x y z : K) (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcx : x ^ n = y) (hcy : y ^ n = z) :
    x ^ (n ^ 2 + n + 1) = 1 := by
  obtain ⟨hp, _⟩ := vieta_prod x y z hx hy hz hxy hxz hyz
  have : x ^ (n ^ 2) = z := by rw [sq, pow_mul, hcx, hcy]
  rw [pow_add, pow_add, this, hcx, pow_one]
  linear_combination hp

end Field

end PerrinI

#print axioms PerrinI.frob_cube
#print axioms PerrinI.cycle_norm_one
#print axioms PerrinI.root_mem_three
