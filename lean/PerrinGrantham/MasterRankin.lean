module

public import PerrinGrantham.FixedDivisor

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PerrinI.Rankin

open Finset Real

def rate (a X : ℝ) : ℝ :=
  X * Real.exp
    (-(H X / (a * v X) *
      (u X + Real.log (u X) / 3)))

def orderLcm (s : Finset ℕ) (d : ℕ → ℕ) : ℕ :=
  s.lcm d

def MasterBound (h C : ℕ) (K a : ℝ) : Prop :=
  ∃ X₀ : ℝ, 1 < X₀ ∧
    ∀ X : ℝ, X₀ ≤ X →
    ∀ (s : Finset ℕ) (d : ℕ → ℕ),
      (∀ p ∈ s, p.Prime ∧
        0 < d p ∧ d p ∣ p ^ h - 1) →
      multiplicityBound s d C K a →
      rootBlockBound (orderLcm s d) h C →
      ∀ N : Finset ℕ,
        (∀ n ∈ N,
          1 < n ∧
          ¬ n.Prime ∧
          (n : ℝ) ≤ X ∧
          n.primeFactors ⊆ s ∧
          ∀ p ∈ n.primeFactors, d p ∣ n ^ h - 1) →
        (N.card : ℝ) ≤ rate a X

def MasterTarget : Prop :=
  ∀ (h C : ℕ) (K a : ℝ),
    2 ≤ h → 1 ≤ C → 1 ≤ K →
    3 / 2 ≤ a → a ≤ 2 →
    MasterBound h C K a

theorem finite_rankin_sum
    (s M : Finset ℕ) (a X : ℝ)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : delta a X ≤ 1 / 2)
    (hm : ∀ m ∈ M,
      m ≠ 0 ∧ m.primeFactors ⊆ s) :
    (∑ m ∈ M, (m : ℝ) ^ (-1 + delta a X))
      ≤ eulerProd s a X := by
  classical

  let f : ℕ →* ℝ :=
    { toFun := fun n =>
        (n : ℝ) ^ (-1 + delta a X)
      map_one' := by simp
      map_mul' := by
        intro m n
        simp only [Nat.cast_mul]
        exact Real.mul_rpow
          (by positivity) (by positivity) }

  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    obtain ⟨hz, hz'⟩ := prime_weight_small hp hd
    change ‖(p : ℝ) ^ (-1 + delta a X)‖ < 1
    rw [Real.norm_eq_abs, abs_of_pos hz]
    linarith

  have he :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := f) hf s).2

  have hfilter : s.filter Nat.Prime = s :=
    Finset.filter_true_of_mem hs

  rw [hfilter] at he

  let emb : {m // m ∈ M} ↪ Nat.factoredNumbers s :=
    { toFun := fun m =>
        ⟨m.val,
          Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
            (hm m.val m.property)⟩
      inj' := by
        intro x y heq
        apply Subtype.ext
        have h' := congrArg Subtype.val heq
        simpa using h' }

  have hnonneg :
      ∀ m : Nat.factoredNumbers s, 0 ≤ f m.val := by
    intro m
    change 0 ≤ (m.val : ℝ) ^ (-1 + delta a X)
    positivity

  have hsum :=
    sum_le_hasSum (M.attach.map emb)
      (fun m _ => hnonneg m) he

  rw [Finset.sum_map] at hsum
  unfold eulerProd
  rw [← Finset.sum_attach M
    (fun m : ℕ => (m : ℝ) ^ (-1 + delta a X))]
  exact hsum

theorem rankin_count_below
    (s M : Finset ℕ) (a X Y : ℝ)
    (hY : 0 < Y)
    (hs : ∀ p ∈ s, p.Prime)
    (hd : delta a X ≤ 1 / 2)
    (hm : ∀ m ∈ M,
      m ≠ 0 ∧ m.primeFactors ⊆ s)
    (hbelow : ∀ m ∈ M, (m : ℝ) ≤ Y) :
    (M.card : ℝ) ≤
      Y ^ (1 - delta a X) * eulerProd s a X := by
  have he := finite_rankin_sum s M a X hs hd hm

  have hterm : ∀ m ∈ M,
      (1 : ℝ) ≤ Y ^ (1 - delta a X) *
        (m : ℝ) ^ (-1 + delta a X) := by
    intro m hmem
    have hm0 : 0 < (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (hm m hmem).1
    have hmono :=
      Real.rpow_le_rpow_of_nonpos hm0
        (hbelow m hmem)
        (show -1 + delta a X ≤ 0 by linarith)
    calc
      (1 : ℝ) =
          Y ^ (1 - delta a X) *
          Y ^ (-1 + delta a X) := by
        rw [← Real.rpow_add hY]
        ring_nf
        simp
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

  calc
    _ = ∑ _m ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ m ∈ M,
        Y ^ (1 - delta a X) *
          (m : ℝ) ^ (-1 + delta a X) :=
      Finset.sum_le_sum hterm
    _ = Y ^ (1 - delta a X) *
        (∑ m ∈ M, (m : ℝ) ^ (-1 + delta a X)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left he (by positivity)

theorem rankin_reciprocal_tail
    (s M : Finset ℕ) (a X Z : ℝ)
    (hZ : 0 < Z)
    (hs : ∀ p ∈ s, p.Prime)
    (hd0 : 0 ≤ delta a X)
    (hd : delta a X ≤ 1 / 2)
    (hm : ∀ m ∈ M,
      m ≠ 0 ∧ m.primeFactors ⊆ s)
    (habove : ∀ m ∈ M, Z ≤ (m : ℝ)) :
    (∑ m ∈ M, (m : ℝ)⁻¹)
      ≤ Z ^ (-delta a X) * eulerProd s a X := by
  have he := finite_rankin_sum s M a X hs hd hm

  have hterm : ∀ m ∈ M,
      (m : ℝ)⁻¹ ≤ Z ^ (-delta a X) *
        (m : ℝ) ^ (-1 + delta a X) := by
    intro m hmem
    have hm0 : 0 < (m : ℝ) :=
      hZ.trans_le (habove m hmem)
    have hmono :=
      Real.rpow_le_rpow_of_nonpos hZ
        (habove m hmem) (neg_nonpos.mpr hd0)
    calc
      _ = (m : ℝ) ^ (-delta a X) *
          (m : ℝ) ^ (-1 + delta a X) := by
        rw [← Real.rpow_add hm0]
        rw [show -delta a X + (-1 + delta a X)
          = -1 by ring]
        exact (Real.rpow_neg_one _).symm
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hmono (by positivity)

  calc
    _ ≤ ∑ m ∈ M,
        Z ^ (-delta a X) *
          (m : ℝ) ^ (-1 + delta a X) :=
      Finset.sum_le_sum hterm
    _ = Z ^ (-delta a X) *
        (∑ m ∈ M, (m : ℝ) ^ (-1 + delta a X)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left he (by positivity)

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.finite_rankin_sum
#print axioms PerrinI.Rankin.rankin_count_below
#print axioms PerrinI.Rankin.rankin_reciprocal_tail
