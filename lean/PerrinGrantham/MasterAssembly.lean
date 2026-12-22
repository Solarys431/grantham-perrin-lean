module

public import PerrinGrantham.MasterFamigliaC

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

def localOrder (d : ℕ → ℕ) (m : ℕ) : ℕ :=
  orderLcm m.primeFactors d

def divisorPool (N : Finset ℕ) : Finset ℕ :=
  N.biUnion Nat.divisors

def fibre (N : Finset ℕ) (m : ℕ) : Finset ℕ :=
  N.filter (fun n => m ∣ n)

def MasterCandidates
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h : ℕ) (X : ℝ) : Prop :=
  ∀ n ∈ N,
    1 < n ∧ ¬ n.Prime ∧ (n : ℝ) ≤ X ∧
    n.primeFactors ⊆ s ∧
    ∀ p ∈ n.primeFactors, d p ∣ n ^ h - 1

theorem pool_properties
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h m : ℕ) (X : ℝ)
    (hh : 2 ≤ h)
    (hN : MasterCandidates N s d h X)
    (hm : m ∈ divisorPool N) :
    0 < m ∧
    m.primeFactors ⊆ s ∧
    0 < localOrder d m ∧
    localOrder d m ∣ orderLcm s d ∧
    (localOrder d m : ℝ) ≤ X ^ h := by
  obtain ⟨n, hn, hmn⟩ :=
    Finset.mem_biUnion.mp hm
  obtain ⟨hn1, _, hnx, hns, hnd⟩ := hN n hn
  have hd := Nat.dvd_of_mem_divisors hmn
  obtain ⟨h0, _, hs, hx⟩ :=
    orderLcm_divisor_bounds d s
      hn1 hh hnx hns hnd hd
  refine ⟨Nat.pos_of_mem_divisors hmn, ?_,
    h0, hs, hx⟩
  exact (Nat.primeFactors_mono hd
    (by omega : n ≠ 0)).trans hns

theorem pool_fibre_bound
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h C m : ℕ) (X W : ℝ)
    (hh : 2 ≤ h)
    (hX : 0 ≤ X)
    (hN : MasterCandidates N s d h X)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hW : ∀ D : ℕ, 0 < D →
      (D : ℝ) ≤ X ^ h →
      (C : ℝ) ^ D.primeFactors.card ≤ W)
    (hm : m ∈ divisorPool N) :
    ((fibre N m).card : ℝ) ≤
      (X / ((m : ℝ) * (localOrder d m : ℝ)) + 1)
        * W := by
  obtain ⟨hm0, _, hD0, _, hDX⟩ :=
    pool_properties N s d h m X hh hN hm
  have hf :
      ∀ n ∈ fibre N m,
        1 < n ∧ (n : ℝ) ≤ X ∧
        n.primeFactors ⊆ s ∧
        (∀ p ∈ n.primeFactors,
          d p ∣ n ^ h - 1) ∧ m ∣ n := by
    intro n hn
    obtain ⟨hnN, hmn⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, _, hnx, hns, hnd⟩ := hN n hnN
    exact ⟨h1, hnx, hns, hnd, hmn⟩

  have hc := master_fibre_count
    (fibre N m) d s m h C X
    hm0 hh hX hr hf

  apply hc.trans
  exact mul_le_mul_of_nonneg_left
    (hW (localOrder d m) hD0 hDX)
    (by positivity)

def LargeOrderCase (d : ℕ → ℕ)
    (X B : ℝ) (n : ℕ) : Prop :=
  ∃ m ∈ n.divisors,
    (m : ℝ) ≤ X / B ∧
    B ≤ (localOrder d m : ℝ)

theorem master_family_A
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h C : ℕ) (X B W : ℝ)
    (hh : 2 ≤ h)
    (hX : 1 ≤ X)
    (hB : 1 ≤ B)
    (hW0 : 0 ≤ W)
    (hN : MasterCandidates N s d h X)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hW : ∀ D : ℕ, 0 < D →
      (D : ℝ) ≤ X ^ h →
      (C : ℝ) ^ D.primeFactors.card ≤ W)
    (hA : ∀ n ∈ N, LargeOrderCase d X B n) :
    (N.card : ℝ) ≤
      2 * (X / B) * W * (1 + Real.log X) := by
  classical
  let I : Finset ℕ :=
    (divisorPool N).filter
      (fun m =>
        (m : ℝ) ≤ X / B ∧
        B ≤ (localOrder d m : ℝ))

  apply large_order_cover N I
    (fibre N) (localOrder d) X B W hX hB hW0

  · intro m hm
    obtain ⟨hmem, hmT, hmD⟩ :=
      Finset.mem_filter.mp hm
    have hm0 :=
      (pool_properties N s d h m X hh hN hmem).1
    exact ⟨hm0, hmT, hmD⟩

  · intro n hn
    obtain ⟨m, hmn, hmT, hmD⟩ := hA n hn
    have hpool : m ∈ divisorPool N :=
      Finset.mem_biUnion.mpr ⟨n, hn, hmn⟩
    exact ⟨m,
      Finset.mem_filter.mpr ⟨hpool, hmT, hmD⟩,
      Finset.mem_filter.mpr
        ⟨hn, Nat.dvd_of_mem_divisors hmn⟩⟩

  · intro m hm
    exact pool_fibre_bound N s d h C m X W
      hh (by linarith) hN hr hW
      (Finset.mem_filter.mp hm).1

def SmallOrderCase (d : ℕ → ℕ)
    (X B Z : ℝ) (n : ℕ) : Prop :=
  ∃ m ∈ n.divisors,
    Z ≤ (m : ℝ) ∧
    (m : ℝ) ≤ X / B ∧
    (localOrder d m : ℝ) ≤ B

def EulerAt
    (s : Finset ℕ) (d : ℕ → ℕ)
    (h C : ℕ) (K a X E : ℝ) : Prop :=
  ∀ D : ℕ, 0 < D →
    (D : ℝ) ≤ X ^ h →
    D ∣ orderLcm s d →
    ∀ t : Finset ℕ,
      (∀ p ∈ t, p.Prime ∧
        0 < d p ∧ d p ∣ D ∧
        d p ∣ p ^ h - 1) →
      multiplicityBound t d C K a →
      rootBlockBound D h C →
      eulerProd t a X ≤ E

theorem master_family_B
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h C : ℕ) (K a X B Z W : ℝ)
    (hh : 2 ≤ h)
    (hX : 1 ≤ X)
    (hB : 1 ≤ B)
    (hBX : B ≤ X)
    (hZ : 0 < Z)
    (hW0 : 0 ≤ W)
    (hd0 : 0 ≤ delta a X)
    (hd1 : delta a X ≤ 1 / 2)
    (hN : MasterCandidates N s d h X)
    (hs : ∀ p ∈ s, p.Prime ∧
      0 < d p ∧ d p ∣ p ^ h - 1)
    (hm : multiplicityBound s d C K a)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hW : ∀ D : ℕ, 0 < D →
      (D : ℝ) ≤ X ^ h →
      (C : ℝ) ^ D.primeFactors.card ≤ W)
    (he : EulerAt s d h C K a X W)
    (hcase : ∀ n ∈ N, SmallOrderCase d X B Z n) :
    (N.card : ℝ) ≤
      2 * X * W * (Z ^ (-delta a X) * W) *
        (1 + Real.log X) := by
  classical

  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := by linarith

  let I : Finset ℕ :=
    (divisorPool N).filter
      (fun m =>
        Z ≤ (m : ℝ) ∧
        (m : ℝ) ≤ X / B ∧
        (localOrder d m : ℝ) ≤ B)

  let J : Finset ℕ := I.image (localOrder d)

  let group : ℕ → Finset ℕ :=
    fun D => I.filter (fun m => localOrder d m = D)

  let candidates : ℕ → Finset ℕ :=
    fun D => (group D).biUnion (fibre N)

  have hJ : ∀ D ∈ J,
      0 < D ∧ (D : ℝ) ≤ B ∧
      D ∣ orderLcm s d ∧ (D : ℝ) ≤ X ^ h := by
    intro D hD
    obtain ⟨m, hmi, rfl⟩ :=
      Finset.mem_image.mp hD
    obtain ⟨hpool, _, _, hDB⟩ :=
      Finset.mem_filter.mp hmi
    obtain ⟨_, _, hD0, hDs, hDX⟩ :=
      pool_properties N s d h m X hh hN hpool
    exact ⟨hD0, hDB, hDs, hDX⟩

  have hcover :
      ∀ n ∈ N, ∃ D ∈ J, n ∈ candidates D := by
    intro n hn
    obtain ⟨m, hmn, hmZ, hmT, hmB⟩ :=
      hcase n hn
    have hpool : m ∈ divisorPool N :=
      Finset.mem_biUnion.mpr ⟨n, hn, hmn⟩
    have hmi : m ∈ I :=
      Finset.mem_filter.mpr
        ⟨hpool, hmZ, hmT, hmB⟩
    refine ⟨localOrder d m,
      Finset.mem_image_of_mem _ hmi, ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨m,
        Finset.mem_filter.mpr ⟨hmi, rfl⟩,
        Finset.mem_filter.mpr
          ⟨hn, Nat.dvd_of_mem_divisors hmn⟩⟩

  apply card_cover_harmonic N J candidates
    (2 * X * W * (Z ^ (-delta a X) * W))
    X (by positivity) hX
  · intro D hD
    obtain ⟨hD0, hDB, _, _⟩ := hJ D hD
    exact ⟨hD0, hDB.trans hBX⟩

  · exact hcover

  · intro D hD
    obtain ⟨hD0, hDB, hDs, hDX⟩ := hJ D hD

    have hgroup : ∀ m ∈ group D,
        m ≠ 0 ∧ m.primeFactors ⊆ s ∧
        orderLcm m.primeFactors d = D ∧
        Z ≤ (m : ℝ) := by
      intro m hmg
      obtain ⟨hmi, heq⟩ :=
        Finset.mem_filter.mp hmg
      obtain ⟨hpool, hmZ, _, _⟩ :=
        Finset.mem_filter.mp hmi
      obtain ⟨hm0, hms, _, _, _⟩ :=
        pool_properties N s d h m X hh hN hpool
      exact ⟨hm0.ne', hms, heq, hmZ⟩

    have htail :=
      tail_same_order s (group D) d D h C
        K a X Z W hZ hd0 hd1 hD0 hDX hDs
        hs hm hr hgroup
        (he D hD0 hDX hDs)

    apply small_order_group
      (candidates D) (group D) (fibre N)
      X B D W (Z ^ (-delta a X) * W)
      hX0 hB0 (by exact_mod_cast hD0)
      hDB hW0

    · intro m hmg
      obtain ⟨hmi, _⟩ := Finset.mem_filter.mp hmg
      obtain ⟨hpool, _, hmT, _⟩ :=
        Finset.mem_filter.mp hmi
      exact ⟨(pool_properties N s d h m X
        hh hN hpool).1, hmT⟩

    · intro n hn
      exact Finset.mem_biUnion.mp hn

    · intro m hmg
      obtain ⟨hmi, heq⟩ :=
        Finset.mem_filter.mp hmg
      have hpool :=
        (Finset.mem_filter.mp hmi).1
      have hf :=
        pool_fibre_bound N s d h C m X W
          hh hX0.le hN hr hW hpool
      rw [heq] at hf
      exact hf

    · exact htail

theorem master_family_C
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h C : ℕ) (K a X B W : ℝ)
    (hh : 2 ≤ h)
    (hX : 1 ≤ X)
    (hB : 1 ≤ B)
    (hBX : B ≤ X)
    (hK : 1 ≤ K)
    (ha : 3 / 2 ≤ a)
    (ha' : a ≤ 2)
    (hN : MasterCandidates N s d h X)
    (hs : ∀ p ∈ s, p.Prime ∧
      0 < d p ∧ d p ∣ p ^ h - 1)
    (hm : multiplicityBound s d C K a)
    (hW : ∀ D : ℕ, 0 < D →
      (D : ℝ) ≤ X ^ h →
      (C : ℝ) ^ D.primeFactors.card ≤ W)
    (hcase : ∀ n ∈ N,
      X / B < (n : ℝ) ∧
      ¬ LargeOrderCase d X B n ∧
      ¬ SmallOrderCase d X B
        (X / B ^ (2 * h + 2)) n) :
    (N.card : ℝ) ≤ K * W * (X / B) := by
  classical

  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := by linarith
  have hT : 1 ≤ X / B :=
    (le_div_iff₀ hB0).mpr (by simpa using hBX)

  have hwit : ∀ n ∈ N,
      ∃ ℓ ∈ s, ℓ ∣ n ∧
        B ^ (2 * h + 1) < (ℓ : ℝ) ∧
        (d ℓ : ℝ) ≤ B ^ h := by
    intro n hn
    obtain ⟨hn1, hnp, hnx, hns, hnd⟩ :=
      hN n hn
    obtain ⟨hbig, hnotA, hnotB⟩ :=
      hcase n hn

    let I : Finset ℕ :=
      n.divisors.filter (fun m => (m : ℝ) ≤ X / B)

    have hI : I.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Nat.one_mem_divisors.mpr (by omega)
      · simpa using hT

    let m := I.max' hI
    have hmi : m ∈ I := I.max'_mem hI
    obtain ⟨hmn, hmT⟩ := Finset.mem_filter.mp hmi
    have hm0 := Nat.pos_of_mem_divisors hmn

    have hsmall : ∀ r ∈ n.divisors,
        (r : ℝ) ≤ X / B →
        (localOrder d r : ℝ) < B := by
      intro r hr hrT
      exact lt_of_not_ge
        (fun hge => hnotA ⟨r, hr, hrT, hge⟩)

    have hmZ :
        (m : ℝ) ≤ X / B ^ (2 * h + 2) := by
      have hlt : (m : ℝ) < X / B ^ (2 * h + 2) :=
        lt_of_not_ge (fun hge =>
          hnotB ⟨m, hmn, hge, hmT,
            (hsmall m hmn hmT).le⟩)
      exact hlt.le

    have hmax : ∀ r ∈ n.divisors,
        (r : ℝ) ≤ X / B → r ≤ m := by
      intro r hr hrT
      exact I.le_max' r
        (Finset.mem_filter.mpr ⟨hr, hrT⟩)

    have hd : ∀ q ∈ n.primeFactors,
        0 < d q ∧ d q ∣ q ^ h - 1 ∧
        d q ∣ n ^ h - 1 := by
      intro q hq
      obtain ⟨_, hd0, hdq⟩ := hs q (hns hq)
      exact ⟨hd0, hdq, hnd q hq⟩

    have hA : ∀ q ∈ n.primeFactors,
        (q : ℝ) ≤ X / B → (d q : ℝ) < B := by
      intro q hq hqT
      have hp := Nat.prime_of_mem_primeFactors hq
      have hqdiv : q ∈ n.divisors :=
        Nat.mem_divisors.mpr
          ⟨Nat.dvd_of_mem_primeFactors hq, by omega⟩
      have ht := hsmall q hqdiv hqT
      simpa [localOrder, orderLcm, hp.primeFactors]
        using ht

    obtain ⟨ℓ, hℓ, hL, hY⟩ :=
      family_C_witness n m h d X B hB
        (by omega) hX0 hn1 hnp hnx hbig
        (Nat.dvd_of_mem_divisors hmn) hm0 hmZ
        hmax hd hA

    exact ⟨ℓ, hns hℓ,
      Nat.dvd_of_mem_primeFactors hℓ, hL, hY⟩

  have hY : 1 ≤ B ^ h := one_le_pow₀ hB

  have hw :
      ∀ b : ℕ, 0 < b → (b : ℝ) ≤ B ^ h →
        (C : ℝ) ^ b.primeFactors.card ≤ W := by
    intro b hb hby
    exact hW b hb
      (hby.trans (pow_le_pow_left₀ hB0.le hBX h))

  have hc := family_C_bound
    N s d C K a W X (B ^ h) (B ^ (2 * h + 1))
    (fun p hp => (hs p hp).2.1)
    hm (by linarith) (by linarith) ha' hY
    (by positivity) hX0.le hw
    (fun n hn => ⟨by have := (hN n hn).1; omega,
      (hN n hn).2.2.1⟩)
    hwit

  apply hc.trans
  have he : B ^ (2 * h + 1) = (B ^ h) ^ 2 * B := by
    rw [pow_succ, mul_comm 2 h, pow_mul]
  rw [he]
  have hp : 0 < B ^ h := by positivity
  apply le_of_eq
  field_simp

theorem split_card_real
    (N : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P]
    (A B : ℝ)
    (h1 : ((N.filter P).card : ℝ) ≤ A)
    (h2 : ((N.filter (fun n => ¬ P n)).card : ℝ) ≤ B) :
    (N.card : ℝ) ≤ A + B := by
  have he := Finset.card_filter_add_card_filter_not
    (s := N) P
  have he' :
      ((N.filter P).card : ℝ) +
      ((N.filter (fun n => ¬ P n)).card : ℝ)
        = (N.card : ℝ) := by exact_mod_cast he
  rw [← he']
  exact add_le_add h1 h2

theorem candidates_subset
    {N M s : Finset ℕ} {d : ℕ → ℕ}
    {h : ℕ} {X : ℝ}
    (hsub : M ⊆ N)
    (hn : MasterCandidates N s d h X) :
    MasterCandidates M s d h X :=
  fun n hmem => hn n (hsub hmem)

theorem master_recomposition
    (N s : Finset ℕ) (d : ℕ → ℕ)
    (h C : ℕ) (K a X B W : ℝ)
    (hh : 2 ≤ h)
    (hX : 1 ≤ X)
    (hB : 1 ≤ B)
    (hBX : B ≤ X)
    (hK : 1 ≤ K)
    (ha : 3 / 2 ≤ a)
    (ha' : a ≤ 2)
    (hW0 : 1 ≤ W)
    (hd0 : 0 ≤ delta a X)
    (hd1 : delta a X ≤ 1 / 2)
    (hN : MasterCandidates N s d h X)
    (hs : ∀ p ∈ s,
      p.Prime ∧ 0 < d p ∧ d p ∣ p ^ h - 1)
    (hm : multiplicityBound s d C K a)
    (hr : rootBlockBound (orderLcm s d) h C)
    (hW : ∀ D : ℕ, 0 < D →
      (D : ℝ) ≤ X ^ h →
      (C : ℝ) ^ D.primeFactors.card ≤ W)
    (he : EulerAt s d h C K a X W) :
    let Z := X / B ^ (2 * h + 2)
    (N.card : ℝ) ≤
      X / B +
      2 * (X / B) * W * (1 + Real.log X) +
      2 * X * W * (Z ^ (-delta a X) * W) *
        (1 + Real.log X) +
      K * W * (X / B) := by
  classical
  intro Z

  have hX0 : 0 < X := by linarith
  have hB0 : 0 < B := by linarith
  have hw0 : 0 ≤ W := by linarith
  have hZ : 0 < Z := by
    dsimp [Z]
    positivity

  let P₀ : ℕ → Prop := fun n => (n : ℝ) ≤ X / B
  let P₁ := LargeOrderCase d X B
  let P₂ := SmallOrderCase d X B Z

  let N₀ := N.filter P₀
  let N₁ := N.filter (fun n => ¬ P₀ n)
  let N₂ := N₁.filter (fun n => ¬ P₁ n)
  let N₃ := N₂.filter (fun n => ¬ P₂ n)

  have hN₁ : MasterCandidates N₁ s d h X :=
    candidates_subset (Finset.filter_subset _ _) hN

  have hN₂ : MasterCandidates N₂ s d h X :=
    candidates_subset (Finset.filter_subset _ _) hN₁

  have hN₃ : MasterCandidates N₃ s d h X :=
    candidates_subset (Finset.filter_subset _ _) hN₂

  have hsmall : (N₀.card : ℝ) ≤ X / B := by
    have hc := multiples_card N₀ 1 (X / B)
      (by norm_num) (by positivity)
      (by
        intro n hn
        obtain ⟨hnN, hle⟩ := Finset.mem_filter.mp hn
        have hn1 := (hN n hnN).1
        exact ⟨by omega, hle⟩)
    simpa using hc

  have hA :
      ((N₁.filter P₁).card : ℝ) ≤
        2 * (X / B) * W * (1 + Real.log X) := by
    apply master_family_A
      (N₁.filter P₁) s d h C X B W
      hh hX hB hw0
      (candidates_subset
        (Finset.filter_subset _ _) hN₁)
      hr hW
    intro n hn
    exact (Finset.mem_filter.mp hn).2

  have hBcase :
      ((N₂.filter P₂).card : ℝ) ≤
        2 * X * W * (Z ^ (-delta a X) * W) *
          (1 + Real.log X) := by
    apply master_family_B
      (N₂.filter P₂) s d h C K a X B Z W
      hh hX hB hBX hZ hw0 hd0 hd1
      (candidates_subset
        (Finset.filter_subset _ _) hN₂)
      hs hm hr hW he
    intro n hn
    exact (Finset.mem_filter.mp hn).2

  have hCcase :
      (N₃.card : ℝ) ≤ K * W * (X / B) := by
    apply master_family_C N₃ s d h C K a X B W
      hh hX hB hBX hK ha ha' hN₃ hs hm hW
    intro n hn
    obtain ⟨hn2, hnotB⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnotA⟩ := Finset.mem_filter.mp hn2
    obtain ⟨_, hnot0⟩ := Finset.mem_filter.mp hn1
    exact ⟨lt_of_not_ge hnot0, hnotA, hnotB⟩

  have hbc := split_card_real N₂ P₂ _ _
    hBcase hCcase
  have habc := split_card_real N₁ P₁ _ _
    hA hbc
  have hall := split_card_real N P₀ _ _
    hsmall habc
  linarith only [hall]

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.pool_properties
#print axioms PerrinI.Rankin.master_family_A
#print axioms PerrinI.Rankin.master_family_B
#print axioms PerrinI.Rankin.master_family_C
#print axioms PerrinI.Rankin.master_recomposition

#print axioms PerrinI.Rankin.pool_properties
#print axioms PerrinI.Rankin.pool_fibre_bound
#print axioms PerrinI.Rankin.master_family_A
#print axioms PerrinI.Rankin.master_family_B
#print axioms PerrinI.Rankin.master_family_C
#print axioms PerrinI.Rankin.split_card_real
#print axioms PerrinI.Rankin.candidates_subset
#print axioms PerrinI.Rankin.master_recomposition
