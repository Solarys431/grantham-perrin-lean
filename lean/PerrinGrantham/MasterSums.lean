module

public import PerrinGrantham.MasterFibre

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

/-- Harmonic bound for an arbitrary finite subset
of the positive integers up to X. -/
theorem sparse_harmonic
    (S : Finset ℕ) {X : ℝ}
    (hX : 1 ≤ X)
    (hS : ∀ m ∈ S, 0 < m ∧ (m : ℝ) ≤ X) :
    (∑ m ∈ S, (m : ℝ)⁻¹)
      ≤ 1 + Real.log X := by
  let k := ⌊X⌋₊
  have hk : 1 ≤ k :=
    Nat.le_floor (by simpa using hX)
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast hk
  have hkX : (k : ℝ) ≤ X :=
    Nat.floor_le (by linarith)

  have hsub : S ⊆ Finset.Icc 1 k := by
    intro m hm
    obtain ⟨hm0, hmX⟩ := hS m hm
    exact Finset.mem_Icc.mpr
      ⟨hm0, Nat.le_floor hmX⟩

  calc
    _ ≤ ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg
        hsub (by intro m _ _; positivity)
    _ ≤ 1 + Real.log (k : ℝ) :=
      harmonic_real_le k
    _ ≤ 1 + Real.log X :=
      add_le_add le_rfl (Real.log_le_log hk0 hkX)

/-- A finite cover does not require disjointness. -/
theorem card_cover_real
    (N I : Finset ℕ)
    (F : ℕ → Finset ℕ)
    (hcov : ∀ n ∈ N, ∃ i ∈ I, n ∈ F i) :
    (N.card : ℝ) ≤
      ∑ i ∈ I, ((F i).card : ℝ) := by
  classical
  have hsub : N ⊆ I.biUnion F := by
    intro n hn
    exact Finset.mem_biUnion.mpr (hcov n hn)
  have hc : N.card ≤ ∑ i ∈ I, (F i).card :=
    (Finset.card_le_card hsub).trans
      Finset.card_biUnion_le
  exact_mod_cast hc

/-- Sum a family whose cardinalities are bounded by A/i. -/
theorem card_cover_harmonic
    (N I : Finset ℕ) (F : ℕ → Finset ℕ)
    (A X : ℝ)
    (hA : 0 ≤ A) (hX : 1 ≤ X)
    (hI : ∀ i ∈ I, 0 < i ∧ (i : ℝ) ≤ X)
    (hcov : ∀ n ∈ N, ∃ i ∈ I, n ∈ F i)
    (hs : ∀ i ∈ I,
      ((F i).card : ℝ) ≤ A / (i : ℝ)) :
    (N.card : ℝ) ≤ A * (1 + Real.log X) := by
  calc
    _ ≤ _ := card_cover_real N I F hcov
    _ ≤ ∑ i ∈ I, A / (i : ℝ) :=
      Finset.sum_le_sum hs
    _ = A * ∑ i ∈ I, (i : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (sparse_harmonic I hX hI) hA

theorem large_order_numeric
    (X B m D W : ℝ)
    (hX : 0 < X)
    (hB : 0 < B)
    (hm : 0 < m)
    (hD : B ≤ D)
    (hmB : m ≤ X / B)
    (hW : 0 ≤ W) :
    (X / (m * D) + 1) * W
      ≤ (2 * (X / B) * W) / m := by
  have h1 : m * B ≤ X :=
    (le_div_iff₀ hB).mp hmB

  have h2 : 1 ≤ X / (m * B) := by
    rw [le_div_iff₀ (by positivity)]
    simpa using h1

  have h3 :
      X / (m * D) ≤ X / (m * B) :=
    div_le_div_of_nonneg_left hX.le
      (by positivity)
      (mul_le_mul_of_nonneg_left hD hm.le)

  calc
    _ ≤ (2 * (X / (m * B))) * W :=
      mul_le_mul_of_nonneg_right
        (by linarith) hW
    _ = _ := by
      field_simp
      <;> ring

theorem large_order_cover
    (N I : Finset ℕ)
    (F : ℕ → Finset ℕ)
    (L : ℕ → ℕ)
    (X B W : ℝ)
    (hX : 1 ≤ X)
    (hB : 1 ≤ B)
    (hW : 0 ≤ W)
    (hI : ∀ m ∈ I,
      0 < m ∧ (m : ℝ) ≤ X / B ∧
        B ≤ (L m : ℝ))
    (hcov : ∀ n ∈ N, ∃ m ∈ I, n ∈ F m)
    (hf : ∀ m ∈ I,
      ((F m).card : ℝ) ≤
        (X / ((m : ℝ) * (L m : ℝ)) + 1) * W) :
    (N.card : ℝ) ≤
      2 * (X / B) * W * (1 + Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := by linarith
  apply card_cover_harmonic N I F
    (2 * (X / B) * W) X
    (by positivity) hX
  · intro m hm
    obtain ⟨hm0, hmB, _⟩ := hI m hm
    refine ⟨hm0, hmB.trans ?_⟩
    exact div_le_self hX0.le hB
  · exact hcov
  · intro m hm
    obtain ⟨hm0, hmB, hD⟩ := hI m hm
    exact (hf m hm).trans
      (large_order_numeric
        X B m (L m) W hX0 hB0
        (by exact_mod_cast hm0) hD hmB hW)

theorem small_order_numeric
    (X B m D W : ℝ)
    (hB : 0 < B)
    (hm : 0 < m)
    (hD : 0 < D)
    (hDB : D ≤ B)
    (hmB : m ≤ X / B)
    (hW : 0 ≤ W) :
    (X / (m * D) + 1) * W
      ≤ (2 * X * W / D) * m⁻¹ := by
  have h1 : m * D ≤ X :=
    (mul_le_mul_of_nonneg_left hDB hm.le).trans
      ((le_div_iff₀ hB).mp hmB)

  have h2 : 1 ≤ X / (m * D) := by
    rw [le_div_iff₀ (by positivity)]
    simpa using h1

  calc
    _ ≤ (2 * (X / (m * D))) * W :=
      mul_le_mul_of_nonneg_right
        (by linarith) hW
    _ = _ := by
      field_simp
      <;> ring

/-- One complete group of fibres with common order D. -/
theorem small_order_group
    (N I : Finset ℕ)
    (F : ℕ → Finset ℕ)
    (X B D W R : ℝ)
    (hX : 0 < X)
    (hB : 0 < B)
    (hD : 0 < D)
    (hDB : D ≤ B)
    (hW : 0 ≤ W)
    (hI : ∀ m ∈ I,
      0 < m ∧ (m : ℝ) ≤ X / B)
    (hcov : ∀ n ∈ N, ∃ m ∈ I, n ∈ F m)
    (hf : ∀ m ∈ I,
      ((F m).card : ℝ) ≤
        (X / ((m : ℝ) * D) + 1) * W)
    (htail : (∑ m ∈ I, (m : ℝ)⁻¹) ≤ R) :
    (N.card : ℝ) ≤
      (2 * X * W * R) / D := by
  calc
    _ ≤ _ := card_cover_real N I F hcov
    _ ≤ ∑ m ∈ I,
          (2 * X * W / D) * (m : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm0, hmB⟩ := hI m hm
      exact (hf m hm).trans
        (small_order_numeric
          X B m D W hB
          (by exact_mod_cast hm0)
          hD hDB hmB hW)
    _ = (2 * X * W / D) *
          ∑ m ∈ I, (m : ℝ)⁻¹ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * X * W / D) * R :=
      mul_le_mul_of_nonneg_left
        htail (by positivity)
    _ = _ := by ring

theorem multiplicityBound_subset
    {s t : Finset ℕ}
    {d : ℕ → ℕ}
    {C : ℕ} {K a : ℝ}
    (hst : t ⊆ s)
    (hm : multiplicityBound s d C K a) :
    multiplicityBound t d C K a := by
  intro b hb
  have hsub :
      t.filter (fun p => d p = b)
        ⊆ s.filter (fun p => d p = b) := by
    intro p hp
    obtain ⟨hpt, he⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hst hpt, he⟩
  exact (Nat.cast_le.mpr
    (Finset.card_le_card hsub)).trans (hm b hb)

theorem tail_same_order
    (s M : Finset ℕ)
    (d : ℕ → ℕ)
    (D h C : ℕ)
    (K a X Z E : ℝ)
    (hZ : 0 < Z)
    (hd0 : 0 ≤ delta a X)
    (hd1 : delta a X ≤ 1 / 2)
    (hD : 0 < D)
    (hDX : (D : ℝ) ≤ X ^ h)
    (hDs : D ∣ orderLcm s d)
    (hs : ∀ p ∈ s,
      p.Prime ∧ 0 < d p ∧ d p ∣ p ^ h - 1)
    (hm : multiplicityBound s d C K a)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hM : ∀ m ∈ M,
      m ≠ 0 ∧ m.primeFactors ⊆ s ∧
      orderLcm m.primeFactors d = D ∧
      Z ≤ (m : ℝ))
    (he : ∀ t : Finset ℕ,
      (∀ p ∈ t, p.Prime ∧
        0 < d p ∧ d p ∣ D ∧ d p ∣ p ^ h - 1) →
      multiplicityBound t d C K a →
      rootBlockBound D h C →
      eulerProd t a X ≤ E) :
    (∑ m ∈ M, (m : ℝ)⁻¹)
      ≤ Z ^ (-delta a X) * E := by
  classical

  let t := s.filter (fun p => d p ∣ D)

  have hts : t ⊆ s :=
    Finset.filter_subset _ _

  have ht : ∀ p ∈ t,
      p.Prime ∧ 0 < d p ∧
        d p ∣ D ∧ d p ∣ p ^ h - 1 := by
    intro p hp
    obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hd, hpow⟩ := hs p hps
    exact ⟨hpr, hd, hpd, hpow⟩

  have hMt : ∀ m ∈ M,
      m ≠ 0 ∧ m.primeFactors ⊆ t := by
    intro m hmem
    obtain ⟨hm0, hms, hL, _⟩ := hM m hmem
    refine ⟨hm0, ?_⟩
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨hms hp, ?_⟩
    rw [← hL]
    exact Finset.dvd_lcm hp

  have heuler := he t ht
    (multiplicityBound_subset hts hm)
    (rootBlockBound_of_dvd hDs hr)

  have htail :=
    rankin_reciprocal_tail t M a X Z
      hZ (fun p hp => (ht p hp).1)
      hd0 hd1 hMt
      (fun m hmem => (hM m hmem).2.2.2)

  exact htail.trans
    (mul_le_mul_of_nonneg_left heuler
      (by positivity))

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.sparse_harmonic
#print axioms PerrinI.Rankin.card_cover_harmonic
#print axioms PerrinI.Rankin.large_order_cover
#print axioms PerrinI.Rankin.small_order_group
#print axioms PerrinI.Rankin.tail_same_order

#print axioms PerrinI.Rankin.sparse_harmonic
#print axioms PerrinI.Rankin.card_cover_real
#print axioms PerrinI.Rankin.card_cover_harmonic
#print axioms PerrinI.Rankin.large_order_numeric
#print axioms PerrinI.Rankin.large_order_cover
#print axioms PerrinI.Rankin.small_order_numeric
#print axioms PerrinI.Rankin.small_order_group
#print axioms PerrinI.Rankin.multiplicityBound_subset
#print axioms PerrinI.Rankin.tail_same_order
