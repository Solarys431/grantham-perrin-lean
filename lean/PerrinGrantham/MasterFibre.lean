module

public import PerrinGrantham.MasterCopertura

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

/-- A common divisor of n is invertible modulo D
whenever n^h is congruent to 1 modulo D. -/
theorem fibre_coprime
    {n m D h : ℕ}
    (hn : 0 < n)
    (hh : 1 ≤ h)
    (hm : m ∣ n)
    (hd : D ∣ n ^ h - 1) :
    m.Coprime D := by
  have hr : n ^ h ≡ 1 [MOD D] :=
    root_mod_of_dvd hn hd

  have he :
      m * (n / m * n ^ (h - 1)) = n ^ h := by
    rw [← mul_assoc, Nat.mul_div_cancel' hm,
        ← pow_succ', Nat.sub_add_cancel hh]

  exact Nat.coprime_of_mul_modEq_one
    (n / m * n ^ (h - 1))
    (by rw [he]; exact hr)

/-- Quotients have the same residue when the original
numbers do, provided the common divisor is invertible. -/
theorem fibre_cancel
    {i j m D : ℕ}
    (hi : m ∣ i)
    (hj : m ∣ j)
    (hc : m.Coprime D)
    (he : i % D = j % D) :
    (i / m) % D = (j / m) % D := by
  have hmul :
      m * (i / m) ≡ m * (j / m) [MOD D] := by
    rw [Nat.mul_div_cancel' hi,
        Nat.mul_div_cancel' hj]
    exact he
  exact Nat.ModEq.cancel_left_of_coprime
    hc.symm.gcd_eq_one hmul

/-- The two coordinates determine the candidate. -/
theorem fibre_injective
    (N : Finset ℕ) (m D h : ℕ)
    (hh : 1 ≤ h)
    (hs : ∀ n ∈ N,
      0 < n ∧ m ∣ n ∧ D ∣ n ^ h - 1) :
    Set.InjOn
      (fun n : ℕ => (n / m / D, n % D))
      (↑N : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi0, him, hid⟩ := hs i hi
  obtain ⟨_, hjm, _⟩ := hs j hj

  have hc := fibre_coprime hi0 hh him hid
  have hq : i / m / D = j / m / D :=
    congrArg Prod.fst he
  have hr : i % D = j % D :=
    congrArg Prod.snd he
  have hrem := fibre_cancel him hjm hc hr

  have hk : i / m = j / m := by
    calc
      i / m =
          i / m % D + D * (i / m / D) :=
        (Nat.mod_add_div (i / m) D).symm
      _ = j / m % D + D * (j / m / D) := by
        rw [hrem, hq]
      _ = j / m :=
        Nat.mod_add_div (j / m) D

  calc
    i = i / m * m :=
      (Nat.div_mul_cancel him).symm
    _ = j / m * m := by rw [hk]
    _ = j := Nat.div_mul_cancel hjm

theorem fibre_count
    (N : Finset ℕ)
    (m D h : ℕ) (X W : ℝ)
    (hm : 0 < m)
    (hD : 0 < D)
    (hh : 1 ≤ h)
    (hX : 0 ≤ X)
    (hs : ∀ n ∈ N,
      0 < n ∧ m ∣ n ∧
      D ∣ n ^ h - 1 ∧ (n : ℝ) ≤ X)
    (hr :
      ((Finset.Ico 0 (0 + D) |>.filter
        (fun x : ℕ => x ^ h % D = 1 % D)).card : ℝ)
        ≤ W) :
    (N.card : ℝ) ≤
      (X / ((m : ℝ) * D) + 1) * W := by
  classical

  let J := ⌊X / ((m : ℝ) * D)⌋₊
  let R : Finset ℕ :=
    (Finset.Ico 0 (0 + D)).filter
      (fun x : ℕ => x ^ h % D = 1 % D)
  let F : ℕ → ℕ × ℕ :=
    fun n => (n / m / D, n % D)

  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD

  have hinj : Set.InjOn F (↑N : Set ℕ) := by
    apply fibre_injective N m D h hh
    intro n hn
    obtain ⟨hn0, hmn, hdn, _⟩ := hs n hn
    exact ⟨hn0, hmn, hdn⟩

  have hmap :
      Set.MapsTo F (↑N : Set ℕ)
        (↑(Finset.range (J + 1) ×ˢ R) :
          Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨hn0, _, hdn, hnx⟩ := hs n hn

    have hq : n / m / D ≤ J := by
      unfold J
      apply Nat.le_floor
      apply (le_div_iff₀
        (by positivity : 0 < (m : ℝ) * D)).mpr
      have hh' :
          ((n / m / D : ℕ) : ℝ) *
            ((m : ℝ) * D) ≤ (n : ℝ) := by
        rw [Nat.div_div_eq_div_mul]
        exact_mod_cast Nat.div_mul_le_self n (m * D)
      exact hh'.trans hnx

    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le hq)
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr
        ⟨Nat.zero_le _, by simpa using Nat.mod_lt n hD⟩,
        ?_⟩
      change (n % D) ^ h % D = 1 % D
      have he : n ^ h ≡ 1 [MOD D] :=
        root_mod_of_dvd hn0 hdn
      exact ((Nat.mod_modEq n D).pow h).trans he

  have hc :=
    Finset.card_le_card_of_injOn F hmap hinj
  rw [Finset.card_product, Finset.card_range] at hc

  have hJR :
      (J : ℝ) ≤ X / ((m : ℝ) * D) :=
    Nat.floor_le (by positivity)

  have hW : 0 ≤ W :=
    (Nat.cast_nonneg R.card).trans hr

  calc
    _ ≤ ((J : ℝ) + 1) * (R.card : ℝ) := by
      exact_mod_cast hc
    _ ≤ ((J : ℝ) + 1) * W :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (add_le_add_left hJR 1) hW

theorem orderLcm_divisor_bounds
    {n m h : ℕ} {X : ℝ}
    (d : ℕ → ℕ) (s : Finset ℕ)
    (hn : 1 < n)
    (hh : 2 ≤ h)
    (hX : (n : ℝ) ≤ X)
    (hs : n.primeFactors ⊆ s)
    (hd : ∀ p ∈ n.primeFactors,
      d p ∣ n ^ h - 1)
    (hm : m ∣ n) :
    let D := orderLcm m.primeFactors d
    0 < D ∧ D ∣ n ^ h - 1 ∧
      D ∣ orderLcm s d ∧
      (D : ℝ) ≤ X ^ h := by
  let D := orderLcm m.primeFactors d

  have hsub :
      m.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono hm (by omega)

  have hdn : D ∣ n ^ h - 1 := by
    apply Finset.lcm_dvd
    intro p hp
    exact hd p (hsub hp)

  have hds : D ∣ orderLcm s d := by
    apply Finset.lcm_dvd
    intro p hp
    apply Finset.dvd_lcm
    exact hs (hsub hp)

  have hpos : 0 < n ^ h - 1 := by
    exact Nat.sub_pos_of_lt
      (one_lt_pow₀ hn (by omega : h ≠ 0))

  have hDpos : 0 < D :=
    Nat.pos_of_dvd_of_pos hdn hpos

  have hle : D ≤ n ^ h :=
    (Nat.le_of_dvd hpos hdn).trans (Nat.sub_le _ _)

  refine ⟨hDpos, hdn, hds, ?_⟩

  calc
    (D : ℝ) ≤ ((n ^ h : ℕ) : ℝ) := by
      exact_mod_cast hle
    _ = (n : ℝ) ^ h := by rw [Nat.cast_pow]
    _ ≤ X ^ h :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hX _

theorem rootBlockBound_of_dvd
    {D L h C : ℕ}
    (hd : D ∣ L)
    (hr : rootBlockBound L h C) :
    rootBlockBound D h C := by
  intro b t hb hbD
  exact hr b t hb (dvd_trans hbD hd)

theorem master_fibre_count
    (N : Finset ℕ)
    (d : ℕ → ℕ) (s : Finset ℕ)
    (m h C : ℕ) (X : ℝ)
    (hm : 0 < m)
    (hh : 2 ≤ h)
    (hX : 0 ≤ X)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hN : ∀ n ∈ N,
      1 < n ∧
      (n : ℝ) ≤ X ∧
      n.primeFactors ⊆ s ∧
      (∀ p ∈ n.primeFactors,
        d p ∣ n ^ h - 1) ∧ m ∣ n) :
    let D := orderLcm m.primeFactors d
    (N.card : ℝ) ≤
      (X / ((m : ℝ) * D) + 1) *
        (C : ℝ) ^ D.primeFactors.card := by
  classical
  intro D
  by_cases he : N.Nonempty
  · obtain ⟨n, hn⟩ := he
    obtain ⟨hn1, hnx, hns, hnd, hmn⟩ := hN n hn

    obtain ⟨hD0, _, hDs, _⟩ :=
      orderLcm_divisor_bounds d s
        hn1 hh hnx hns hnd hmn

    apply fibre_count N m D h X
      ((C : ℝ) ^ D.primeFactors.card)
      hm hD0 (by omega) hX
    · intro k hk
      obtain ⟨hk1, hkx, hks, hkd, hmk⟩ := hN k hk
      obtain ⟨_, hdK, _, _⟩ :=
        orderLcm_divisor_bounds d s
          hk1 hh hkx hks hkd hmk
      exact ⟨by omega, hmk, hdK, hkx⟩
    · exact hr D 0 hD0 hDs
  · have hEmpty : N = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp he
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.fibre_coprime
#print axioms PerrinI.Rankin.fibre_injective
#print axioms PerrinI.Rankin.fibre_count
#print axioms PerrinI.Rankin.orderLcm_divisor_bounds
#print axioms PerrinI.Rankin.master_fibre_count

#print axioms PerrinI.Rankin.fibre_coprime
#print axioms PerrinI.Rankin.fibre_cancel
#print axioms PerrinI.Rankin.fibre_injective
#print axioms PerrinI.Rankin.fibre_count
#print axioms PerrinI.Rankin.orderLcm_divisor_bounds
#print axioms PerrinI.Rankin.rootBlockBound_of_dvd
#print axioms PerrinI.Rankin.master_fibre_count
