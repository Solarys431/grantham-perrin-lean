module

public import SharpTrace

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

def orientations (d : ℕ) : Finset ℕ := (range d).filter fun w => d ∣ w^2+w+1
def splitFactors (d : ℕ) : Finset ℕ := d.primeFactors.filter fun q => q % 3 = 1

theorem mem_orientations {d w : ℕ} : w ∈ orientations d ↔ w < d ∧ d ∣ w^2+w+1 := by
  simp [orientations]

theorem local_order {q w : ℕ} (hp : q.Prime) (hq : q ≠ 3)
    (hw : q ∣ w^2+w+1) : q%3 = 1 ∧ ¬ q ∣ 2*w+1 := by
  have : Fact q.Prime := ⟨hp⟩
  have e : (w:ZMod q)^2+w+1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hw
    push_cast at this
    exact this
  have nz : (w:ZMod q) ≠ 0 := by intro h; rw [h] at e; norm_num at e
  have hn : (3:ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 3 := fun t => hq ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp t).symm
    simpa using mt (ZMod.natCast_eq_zero_iff 3 q).mp h
  have h1 : (w:ZMod q) ≠ 1 := by
    intro h
    apply hn
    rw [h] at e
    linear_combination e
  have h3 : (w:ZMod q)^3 = 1 := by linear_combination ((w:ZMod q)-1)*e
  have ord : orderOf (w:ZMod q) = 3 :=
    ((Nat.prime_three.dvd_iff_eq (mt orderOf_eq_one_iff.mp h1)).mp
      (orderOf_dvd_of_pow_eq_one h3)).symm
  constructor
  · have H := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [ord] at H
    have := hp.two_le
    omega
  · intro h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hh
    apply hn
    linear_combination 4*e - (2*(w:ZMod q)+1)*hh

private theorem product_eq {n a b : ℕ} (ha : n ∣ a^2+a+1) (hb : n ∣ b^2+b+1) :
    (a+b+1)*a ≡ (a+b+1)*b [MOD n] := by
  rw [show (a+b+1)*a = a^2+a+a*b by ring, show (a+b+1)*b = b^2+b+a*b by ring]
  exact ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
    ((Nat.modEq_zero_iff_dvd.mpr ha).trans (Nat.modEq_zero_iff_dvd.mpr hb).symm))).add_right _

private theorem other_root {q t a : ℕ} (hp : q.Prime)
    (ht : q ∣ t^2+t+1) (ha : q ∣ a^2+a+1) (hne : ¬ a ≡ t [MOD q]) :
    q ∣ t+a+1 := by
  by_contra h
  exact hne (Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr h)
    (product_eq ht ha)).symm

private theorem lift_unique {q k a b : ℕ} (hp : q.Prime) (hq : q ≠ 3)
    (ha : q^k ∣ a^2+a+1) (hb : q^k ∣ b^2+b+1)
    (haq : q ∣ a^2+a+1) (he : a ≡ b [MOD q]) : a ≡ b [MOD q^k] := by
  have hn : ¬ q ∣ a+b+1 := by
    intro h
    apply (local_order hp hq haq).2
    rw [two_mul]
    exact Nat.modEq_zero_iff_dvd.mp (((he.add_left a).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr h))
  exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hn).pow_left k)
    (product_eq ha hb)

private theorem mod_three {w : ℕ} (h : 3 ∣ w^2+w+1) : w ≡ 1 [MOD 3] := by
  have eq : w%3 ≡ w [MOD 3] := Nat.mod_mod _ _
  have f : ∀ i : Fin 3, 3 ∣ i.val^2+i.val+1 → i.val = 1 := by decide
  exact f ⟨w%3, Nat.mod_lt _ (by decide)⟩ (Nat.modEq_zero_iff_dvd.mp
    ((((eq.pow 2).add eq).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr h)))

theorem count_orientations (d : ℕ) :
    (orientations d).card ≤ 2 ^ (splitFactors d).card := by
  rcases (orientations d).eq_empty_or_nonempty with h|⟨t,ht⟩
  · simp [h]
  obtain ⟨htd,ht⟩ := mem_orientations.mp ht
  let code := fun w : ℕ => (splitFactors d).filter (fun q => w % q = t % q)
  rw [← card_powerset]
  apply card_le_card_of_injOn code
  · intro w _
    exact mem_powerset.mpr (filter_subset _ _)
  intro a ha b hb he
  obtain ⟨had,ha⟩ := mem_orientations.mp ha
  obtain ⟨hbd,hb⟩ := mem_orientations.mp hb
  apply Nat.ModEq.eq_of_lt_of_lt _ had hbd
  rw [Nat.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q k hp hqk
  rw [← Int.natAbs_natCast (n := q^k), Int.natAbs_dvd_natAbs, ← Nat.modEq_iff_dvd]
  by_cases hk : k = 0
  · simp [hk, Nat.ModEq, Nat.mod_one]
  have hqd := (dvd_pow_self q hk).trans hqk
  have haq := hqd.trans ha
  have hbq := hqd.trans hb
  by_cases h3 : q = 3
  · subst q
    have h1 : k < 2 := by
      by_contra! h
      exact no_nine ha ((pow_dvd_pow 3 h).trans hqk)
    rw [show k = 1 by omega, pow_one]
    exact (mod_three haq).trans (mod_three hbq).symm
  have hmem : q ∈ splitFactors d :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hqd,by omega⟩,(local_order hp h3 haq).1⟩
  have key : a ≡ t [MOD q] ↔ b ≡ t [MOD q] := by
    have t' : q ∈ code a ↔ q ∈ code b := by rw [he]
    simpa [code, hmem, Nat.ModEq] using t'
  apply lift_unique hp h3 (hqk.trans ha) (hqk.trans hb) haq
  by_cases hh : a ≡ t [MOD q]
  · exact hh.trans (key.mp hh).symm
  have u := other_root hp (hqd.trans ht) haq hh
  have v := other_root hp (hqd.trans ht) hbq (mt key.mpr hh)
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl t)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1)
      ((Nat.modEq_zero_iff_dvd.mpr u).trans (Nat.modEq_zero_iff_dvd.mpr v).symm))

end PerrinI.Sharp

#print axioms PerrinI.Sharp.count_orientations
