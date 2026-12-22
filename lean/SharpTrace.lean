module

public import SharpCycle

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

theorem P_growth (n : ℕ) (hn : 1 ≤ n) : P n ≤ 2^n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      rw [P_succ3 (k+1)]
      have h := ih (k+1) (by omega) (by omega)
      have j := ih (k+2) (by omega) (by omega)
      simp only [pow_add, Nat.add_assoc, Nat.reduceAdd] at h j ⊢
      omega

theorem P_step (n : ℕ) : P (n+5) = P (n+4) + P n := by
  rw [P_add5, P_succ3 (n+1), show n+1+1 = n+2 from rfl]
  omega

private theorem inc : StrictMono (fun j => P (j+6)) := by
  have pos (k : ℕ) : 0 < P (k+2) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => decide
      | 1 => decide
      | j+2 =>
        rw [P_succ3 (j+1), show j+1+1 = j+2 from rfl]
        have := ih j (by omega)
        omega
  apply strictMono_nat_of_lt_succ
  intro j
  change P (j+6) < P (j+2+5)
  rw [P_step (j+2)]
  exact Nat.lt_add_of_pos_right (pos j)

private theorem big {i j : ℕ} (h : i < j) (hj : 7 ≤ j) : P i < P j := by
  by_cases hi : 6 ≤ i
  · have hh := inc (show i-6 < j-6 by omega)
    simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel (show 6 ≤ j by omega)] using hh
  have a : P i ≤ P 6 := by interval_cases i <;> decide
  have b := inc (show 0 < j-6 by omega)
  exact lt_of_le_of_lt a (by simpa [Nat.sub_add_cancel (show 6 ≤ j by omega)] using b)

theorem P_collision {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ne : a ≠ b) (e : P a = P b) :
    a^2+a*b+b^2 = 28 ∨ a^2+a*b+b^2 = 91 := by
  have ha6 : a < 7 := by
    by_contra! h
    rcases lt_or_gt_of_ne ne with ht|ht
    · exact (big ht (by omega)).ne e
    · exact (big ht h).ne e.symm
  have hb6 : b < 7 := by
    by_contra! h
    exact (big (by omega : a < b) h).ne e
  have test : ∀ i j : Fin 7, 0 < i.val → 0 < j.val → i.val ≠ j.val → P i.val = P j.val →
      i.val^2+i.val*j.val+j.val^2 = 28 ∨ i.val^2+i.val*j.val+j.val^2 = 91 := by decide
  exact test ⟨a,ha6⟩ ⟨b,hb6⟩ ha hb ne e

private theorem table91 : ∀ i j : Fin 10, i.val^2+i.val*j.val+j.val^2 = 91 →
    ∃ m : Fin 3, ((P (m.val*i.val):ℤ) - P (m.val*j.val)).natAbs = 12 := by
  decide

theorem no91 {p : ℕ} (H : Fibre 91 p) : False := by
  have hp := H.1
  have he := H.2.1
  obtain ⟨w,hw⟩ := H.2.2
  have h := (reduced_witness p w hp hw).2.1
  rw [he] at h
  have hw' : 91 ∣ (w%91)^2+w%91+1 := by exact_mod_cast h
  obtain ⟨a,b,_,_,ha,hb,_,hab,hn⟩ := short_indices (by decide : 7 ≤ 91) (by decide) hw'
  have r := reduce_cycle hp hw
  rw [he] at r
  have bound : Nat.sqrt 91 = 9 := le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  obtain ⟨m,hm⟩ := table91 ⟨a,by omega⟩ ⟨b,by omega⟩ hn
  have hh : p ∣ 12 := by
    rw [← hm]
    simpa using Int.natAbs_dvd_natAbs.mpr (trace_dvd hp he r hab m.val)
  have low := size_prime H
  have : p ∣ 2*2*3 := hh
  rcases hp.dvd_mul.mp this with h4|h3
  · have := Nat.le_of_dvd (by decide : 0 < 2*2) h4
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

end PerrinI.Sharp

#print axioms PerrinI.Sharp.no91
#print axioms PerrinI.Sharp.P_collision
