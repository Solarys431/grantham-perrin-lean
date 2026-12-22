module

public import PerrinGrantham.ApplicazionePerrin

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

-- First half of PerrinI.indices_of_short_nonneg, retaining the original box.
private theorem box_aux (d w b c s : ℤ) (hcyc : d ∣ w ^ 2 + w + 1) (hbc : d ∣ b + c * w)
    (hb0 : 0 ≤ b) (hbs : b ≤ s) (hcs : |c| ≤ s) (hne : b ≠ 0 ∨ c ≠ 0) :
  ∃ A0 B0 : ℤ, 0 ≤ A0 ∧ 0 ≤ B0 ∧ A0 ≤ s ∧ B0 ≤ s ∧ (0 < A0 ∨ 0 < B0) ∧ d ∣ A0 - B0 * w := by
  have hc := abs_le.mp hcs
  rcases le_or_gt c 0 with hc0 | hc0
  · refine ⟨b, -c, hb0, by linarith, hbs, by linarith, ?_, ?_⟩
    · rcases hne with h | h
      · left; exact lt_of_le_of_ne hb0 (Ne.symm h)
      · right; exact neg_pos.mpr (lt_of_le_of_ne hc0 h)
    · have : b - -c * w = b + c * w := by ring
      rw [this]; exact hbc
  · rcases le_or_gt c b with hcb | hcb
    · refine ⟨c, b - c, hc0.le, by linarith, by linarith, by linarith, Or.inl hc0, ?_⟩
      have : c - (b - c) * w = -w * (b + c * w) + c * (w ^ 2 + w + 1) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hbc _) (dvd_mul_of_dvd_right hcyc _)
    · refine ⟨c - b, b, by linarith, hb0, by linarith, hbs, Or.inl (by linarith), ?_⟩
      have : c - b - b * w = w ^ 2 * (b + c * w) - (c * (w - 1) + b) * (w ^ 2 + w + 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hbc _) (dvd_mul_of_dvd_right hcyc _)

private theorem box (d w : ℕ) (hd : 7 ≤ d) (hw : (d:ℤ) ∣ (w:ℤ)^2+w+1) :
    ∃ a b : ℕ, a ≤ d.sqrt ∧ b ≤ d.sqrt ∧ (0 < a ∨ 0 < b) ∧ a ≡ b*w [MOD d] := by
  obtain ⟨u,v,ne,hu,hv,h⟩ := short_vector d (by omega) (w:ℤ)
  obtain ⟨a,b,ha,hb,has,hbs,hpos,hdiv⟩ :
      ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ d.sqrt ∧ b ≤ d.sqrt ∧
        (0 < a ∨ 0 < b) ∧ (d:ℤ) ∣ a - b*w := by
    rcases le_total 0 u with h0 | h0
    · exact box_aux _ _ _ _ _ hw h h0 (le_trans (le_abs_self _) hu) hv ne
    · apply box_aux (d:ℤ) w (-u) (-v) _ hw
      · rw [show -u + -v * (w:ℤ) = -(u+v*w) by ring]
        exact dvd_neg.mpr h
      · omega
      · exact le_trans (neg_le_abs _) hu
      · rwa [abs_neg]
      · omega
  refine ⟨a.toNat,b.toNat,by omega,by omega,by omega,?_⟩
  rw [Nat.modEq_iff_dvd, Nat.cast_mul, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
  exact dvd_sub_comm.mp hdiv

theorem no_nine {d w : ℕ} (hw : d ∣ w^2+w+1) : ¬ 9 ∣ d := by
  intro h
  have H := Nat.modEq_zero_iff_dvd.mpr (h.trans hw)
  have f : ∀ i : Fin 9, ¬ 9 ∣ i.val^2+i.val+1 := by decide
  apply f ⟨w%9, Nat.mod_lt _ (by decide)⟩
  have eq : w%9 ≡ w [MOD 9] := Nat.mod_mod _ _
  exact Nat.modEq_zero_iff_dvd.mp ((((eq.pow 2).add eq).add_right 1).trans H)

private theorem norm_exact {a b d : ℕ} (hd : Odd d)
    (div : d ∣ a^2+a*b+b^2) (ha : a ≤ d.sqrt) (hb : b ≤ d.sqrt)
    (hpos : 0 < a) (hne : a ≠ b) : a^2+a*b+b^2 = d := by
  have lt : a^2+a*b+b^2 < 3*d := by
    have h₁ := Nat.le_sqrt.mp ha
    have h₂ := Nat.le_sqrt.mp hb
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  obtain ⟨m,hm⟩ := div
  have mm : 0 < m ∧ m < 3 := by
    constructor
    · by_contra! h
      rw [show m = 0 by omega, mul_zero] at hm
      nlinarith
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left d h]
  rcases show m = 1 ∨ m = 2 by omega with rfl|rfl
  · simpa using hm
  · obtain ⟨k,hk⟩ := hd
    have e : (a^2+a*b+b^2)%4 = 2 := by rw [hm]; omega
    have u : ∀ i j : Fin 4, (i.val^2+i.val*j.val+j.val^2)%4 ≠ 2 := by decide
    exfalso
    apply u ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
    have ha' : a%4 ≡ a [MOD 4] := Nat.mod_mod _ _
    have hb' : b%4 ≡ b [MOD 4] := Nat.mod_mod _ _
    exact Eq.trans (((ha'.pow 2).add (ha'.mul hb')).add (hb'.pow 2)) e

theorem short_indices {d w : ℕ} (hd : 7 ≤ d) (ho : Odd d) (hw : d ∣ w^2+w+1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ d.sqrt ∧ b ≤ d.sqrt ∧ a ≠ b ∧
       a ≡ b*w [MOD d] ∧ a^2+a*b+b^2 = d := by
  have hw' : (d:ℤ) ∣ (w:ℤ)^2+w+1 := by exact_mod_cast hw
  obtain ⟨a,b,ha,hb,hpos,hab⟩ := box d w hd hw'
  have small : d.sqrt < d := Nat.sqrt_lt.mpr (by nlinarith)
  have hdiv : d ∣ a^2+a*b+b^2 := by
    have eq := ((hab.pow 2).add (hab.mul_right b)).add_right (b^2)
    rw [show (b*w)^2+b*w*b+b^2 = b^2*(w^2+w+1) by ring] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw _)))
  have hb' : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, zero_mul] at hab
    have := hab.eq_of_lt_of_lt (by omega) (by omega)
    omega
  have ha' : 0 < a := by
    by_contra! h
    have e := (hab.mul_right (w+1)).add_right b
    rw [show a = 0 by omega, zero_mul, zero_add,
      show b*w*(w+1)+b = b*(w^2+w+1) by ring] at e
    have := Nat.le_of_dvd hb' (Nat.modEq_zero_iff_dvd.mp
      (e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw _))))
    omega

  have ne : a ≠ b := by
    rintro rfl
    have e : d ∣ 3*a := by
      have hh := Nat.modEq_iff_dvd.mp hab
      rw [Nat.cast_mul] at hh
      have H : (d:ℤ) ∣ 3*(a:ℤ) := by
        rw [show (3:ℤ)*a = a*((w:ℤ)^2+w+1) - ((a:ℤ)*w-a)*(w+2) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hw' _) (dvd_mul_of_dvd_left hh _)
      exact_mod_cast H
    have h₃ := Nat.le_of_dvd (by omega : 0 < 3*a) e
    have hsq := Nat.sqrt_le d
    have hsm : d.sqrt ≤ 3 := by nlinarith
    have h₉ := no_nine hw
    have : d ≠ 9 := fun h => h₉ (h ▸ dvd_refl _)
    obtain ⟨i,hi⟩ := ho
    have : d.sqrt < 3 := Nat.sqrt_lt.mpr (by omega)
    omega
  exact ⟨a,b,ha',hb',ha,hb,ne,hab,norm_exact ho hdiv ha hb ha' ne⟩

end PerrinI.Sharp

#print axioms PerrinI.Sharp.short_indices
