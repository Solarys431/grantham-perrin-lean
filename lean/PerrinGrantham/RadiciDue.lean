module

public import PerrinGrantham.RadiciUnita

@[expose] public section

set_option autoImplicit false

/-!
# Roots of unity modulo every `b` (including powers of two): `r_h(b) ≤ (h²)^ω(b)`

At `2^k`: the solutions of `x² = 1` are at most four (`x ≡ ±1 mod 2^{k-1}`); iterating the squaring map gives at most
`4^j` solutions of `x^{2^j} = 1`; the odd part of `h` acts injectively. With the odd prime powers (`≤ h`, already
certified) and the Chinese remainder theorem this gives the bound for every `b`, as needed by `rootBlockBound` when the
local orders are even (general Grantham).
-/

namespace PerrinI

open Finset

theorem card_four_le (w x y z : ℕ) : ({w, x, y, z} : Finset ℕ).card ≤ 4 := by
  have h1 := card_insert_le w ({x, y, z} : Finset ℕ)
  have h2 := card_insert_le x ({y, z} : Finset ℕ)
  have h3 := card_insert_le y ({z} : Finset ℕ)
  simp only [card_singleton] at h3
  omega

/-- `x² ≡ 1 (mod 2^k)` with `0 ≤ v < 2^k` forces `v ∈ {1, 2^{k-1}+1, 2^{k-1}-1, 2^k-1}`. -/
theorem sq_one_mod_two_pow (k v : ℕ) (hk : 2 ≤ k) (hv : v < 2 ^ k) (h : v ^ 2 % 2 ^ k = 1) :
    v ∈ ({1, 2 * 2 ^ (k - 2) + 1, 2 * 2 ^ (k - 2) - 1, 4 * 2 ^ (k - 2) - 1} : Finset ℕ) := by
  set P := 2 ^ (k - 2) with hP
  have hP0 : 0 < P := by positivity
  have h2k : 2 ^ k = 4 * P := by
    rw [hP, show k = (k - 2) + 2 by omega, pow_add]; norm_num; ring
  rw [h2k] at hv h
  -- v odd
  have hvodd : v % 2 = 1 := by
    have h4 : v ^ 2 % 2 = 1 := by
      have : v ^ 2 % (4 * P) % 2 = v ^ 2 % 2 := Nat.mod_mod_of_dvd _ (Dvd.intro (2 * P) (by ring))
      rw [h] at this; omega
    rcases Nat.even_or_odd v with he | ho
    · obtain ⟨t, rfl⟩ := he; ring_nf at h4; omega
    · obtain ⟨t, rfl⟩ := ho; omega
  obtain ⟨a, rfl⟩ : ∃ a, v = 2 * a + 1 := ⟨v / 2, by omega⟩
  have hdiv : 4 * P ∣ 4 * (a * (a + 1)) := by
    have e : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
    rw [e] at h
    have : (4 * (a * (a + 1)) + 1) % (4 * P) = 1 % (4 * P) := by
      rw [h, Nat.one_mod_eq_one.mpr (by omega)]
    have := (Nat.ModEq.dvd this.symm)
    have h' : ((4 * P : ℕ) : ℤ) ∣ ((4 * (a * (a + 1)) : ℕ) : ℤ) := by
      push_cast at this ⊢; simpa using this
    exact Int.natCast_dvd_natCast.mp h'
  have hPa : P ∣ a * (a + 1) := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdiv
  have hPpow : P = 2 ^ (k - 2) := rfl
  rcases Nat.even_or_odd a with ha | ha
  · -- a even: a+1 odd, P ∣ a
    have hc : Nat.Coprime P (a + 1) := by
      rw [hPpow]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (by rcases ha with ⟨t, rfl⟩; exact ⟨t, by ring⟩))
    obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_right hPa
    have ht2 : t < 2 := by
      by_contra hcon; push Not at hcon
      have : P * 2 ≤ P * t := Nat.mul_le_mul_left P hcon
      omega
    interval_cases t <;> simp [ht] <;> omega
  · -- a odd: P ∣ a + 1
    have hc : Nat.Coprime P a := by
      rw [hPpow]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ha)
    obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hPa
    have ht3 : t < 3 := by
      by_contra hcon; push Not at hcon
      have : P * 3 ≤ P * t := Nat.mul_le_mul_left P hcon
      omega
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; omega
      · exact h0
    interval_cases t <;> simp only [mem_insert, mem_singleton] <;> omega

theorem card_sq_eq_one_le_four (k : ℕ) [NeZero (2 ^ k)] :
    (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ 2 = 1)).card ≤ 4 := by
  classical
  by_cases hk : k < 2
  · have : Fintype.card (ZMod (2 ^ k))ˣ ≤ 4 := by
      calc Fintype.card (ZMod (2 ^ k))ˣ ≤ Fintype.card (ZMod (2 ^ k)) := Fintype.card_le_of_injective (fun u : (ZMod (2 ^ k))ˣ => (u : ZMod (2 ^ k))) (fun a b hab => Units.ext hab)
        _ = 2 ^ k := ZMod.card _
        _ ≤ 4 := by interval_cases k <;> norm_num
    exact (card_filter_le _ _).trans (by simpa using this)
  push Not at hk
  set S := ({1, 2 * 2 ^ (k - 2) + 1, 2 * 2 ^ (k - 2) - 1, 4 * 2 ^ (k - 2) - 1} : Finset ℕ)
  calc (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ 2 = 1)).card ≤ S.card := by
        apply card_le_card_of_injOn (fun u : (ZMod (2 ^ k))ˣ => ZMod.val (u : ZMod (2 ^ k)))
        · intro u hu
          simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hu
          apply sq_one_mod_two_pow k _ hk (ZMod.val_lt _)
          have hz : ((u : ZMod (2 ^ k))) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
          have hz' : (((((u : ZMod (2 ^ k))).val ^ 2 : ℕ)) : ZMod (2 ^ k)) = ((1 : ℕ) : ZMod (2 ^ k)) := by
            push_cast; rw [ZMod.natCast_zmod_val]; exact hz
          rw [ZMod.natCast_eq_natCast_iff'] at hz'
          rw [hz', Nat.one_mod_eq_one.mpr]
          have : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          omega
        · intro u _ w _ huw
          exact Units.ext (ZMod.val_injective _ huw)
    _ ≤ 4 := card_four_le _ _ _ _

theorem card_pow_two_pow_le (k j : ℕ) [NeZero (2 ^ k)] :
    (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ (2 ^ j) = 1)).card ≤ 4 ^ j := by
  classical
  induction j with
  | zero =>
    simp only [pow_zero, pow_one]
    calc (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u = 1)).card ≤ ({1} : Finset (ZMod (2 ^ k))ˣ).card :=
          card_le_card (by intro u hu; simp at hu ⊢; exact hu)
      _ = 1 := card_singleton _
  | succ j ih =>
    set Sj1 := univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ (2 ^ (j + 1)) = 1)
    set Sj := univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ (2 ^ j) = 1)
    have himg : Sj1.image (fun u => u ^ 2) ⊆ Sj := by
      intro y hy
      simp only [Sj1, Sj, mem_image, mem_filter, mem_univ, true_and] at hy ⊢
      obtain ⟨u, hu, rfl⟩ := hy
      rw [← pow_mul, ← pow_succ']; exact hu
    have hfib : ∀ b ∈ Sj1.image (fun u => u ^ 2), (Sj1.filter (fun u => u ^ 2 = b)).card ≤ 4 := by
      intro b hb
      obtain ⟨u0, _, hu0⟩ := mem_image.mp hb
      calc (Sj1.filter (fun u => u ^ 2 = b)).card
          ≤ (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ 2 = 1)).card := by
            apply card_le_card_of_injOn (fun u => u * u0⁻¹)
            · intro u hu
              simp only [coe_filter, Set.mem_setOf_eq] at hu
              simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
              rw [mul_pow, hu.2, inv_pow, hu0, mul_inv_cancel]
            · intro u _ w _ huw
              exact mul_right_cancel huw
        _ ≤ 4 := card_sq_eq_one_le_four k
    have h1 := card_le_mul_card_image Sj1 4 hfib
    have h2 := card_le_card himg
    calc Sj1.card ≤ 4 * (Sj1.image (fun u => u ^ 2)).card := h1
      _ ≤ 4 * Sj.card := Nat.mul_le_mul_left 4 h2
      _ ≤ 4 * 4 ^ j := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (j + 1) := by ring

theorem rootsCount_two_pow_le (k h : ℕ) (hh : 0 < h) :
    haveI : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
    rootsCount (2 ^ k) h ≤ h ^ 2 := by
  classical
  haveI : NeZero (2 ^ k) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [rootsCount_eq_units _ _ hh]
  obtain ⟨j, m, hm, hjm⟩ := Nat.exists_eq_two_pow_mul_odd hh.ne'
  -- the odd part acts injectively on the units of ZMod (2^k)
  have hcardG : Fintype.card (ZMod (2 ^ k))ˣ ∣ 2 ^ k := by
    rw [ZMod.card_units_eq_totient]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · rw [Nat.totient_prime_pow Nat.prime_two h0, show (2 : ℕ) - 1 = 1 from rfl, mul_one]
      exact Nat.pow_dvd_pow 2 (Nat.sub_le k 1)
  have hinj : Set.InjOn (fun u : (ZMod (2 ^ k))ˣ => u ^ m)
      (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ h = 1) : Set (ZMod (2 ^ k))ˣ) := by
    intro x _ y _ hxy
    simp only at hxy
    set z := x * y⁻¹
    have hz : z ^ m = 1 := by rw [mul_pow, hxy, inv_pow, mul_inv_cancel]
    have hzo : orderOf z ∣ m := orderOf_dvd_of_pow_eq_one hz
    have hz2 : orderOf z ∣ 2 ^ k := (orderOf_dvd_card).trans hcardG
    have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hm)
    have hd1 : orderOf z ∣ 1 := by
      have := Nat.dvd_gcd hz2 hzo; rwa [hcop.gcd_eq_one] at this
    have : orderOf z = 1 := Nat.dvd_one.mp hd1
    rw [orderOf_eq_one_iff] at this
    exact mul_inv_eq_one.mp this
  have hmaps : ∀ u ∈ univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ h = 1),
      u ^ m ∈ univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ (2 ^ j) = 1) := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [← pow_mul, mul_comm, ← hjm]; exact hu
  calc (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ h = 1)).card
      ≤ (univ.filter (fun u : (ZMod (2 ^ k))ˣ => u ^ (2 ^ j) = 1)).card := card_le_card_of_injOn _ hmaps hinj
    _ ≤ 4 ^ j := card_pow_two_pow_le k j
    _ = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ h ^ 2 := by
        apply Nat.pow_le_pow_left
        rw [hjm]; exact Nat.le_mul_of_pos_right _ hm.pos

/-- **`r_h(b) ≤ (h²)^ω(b)` for every `b ≥ 1`.** -/
theorem rootsCount_le_general (h : ℕ) (hh : 0 < h) :
    ∀ b : ℕ, (hb : 0 < b) →
      haveI : NeZero b := ⟨hb.ne'⟩
      rootsCount b h ≤ (h ^ 2) ^ b.primeFactors.card := by
  intro b
  induction b using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hb
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.card_singleton, pow_one]
    by_cases hp2 : p = 2
    · subst hp2; exact rootsCount_two_pow_le k h hh
    · exact (rootsCount_prime_pow_le p k h hp hp2 hh).trans (Nat.le_self_pow (by norm_num) h)
  | zero =>
    intro hb; exact absurd hb (lt_irrefl 0)
  | one =>
    intro _
    classical
    simp only [rootsCount, Nat.primeFactors_one, Finset.card_empty, pow_zero]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  | coprime a b ha hb hab iha ihb =>
    intro hab0
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    haveI : NeZero a := ⟨ha0.ne'⟩
    haveI : NeZero b := ⟨hb0.ne'⟩
    rw [rootsCount_mul a b h hab, Nat.Coprime.primeFactors_mul hab,
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hab), pow_add]
    exact Nat.mul_le_mul (iha ha0) (ihb hb0)

end PerrinI

#print axioms PerrinI.sq_one_mod_two_pow
#print axioms PerrinI.card_sq_eq_one_le_four
#print axioms PerrinI.card_pow_two_pow_le
#print axioms PerrinI.rootsCount_two_pow_le
#print axioms PerrinI.rootsCount_le_general
