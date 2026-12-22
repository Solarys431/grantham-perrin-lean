module

public import PerrinGrantham.MasterSums

@[expose] public section

set_option autoImplicit false

/-!
# Master lemma, family C: large primes with small order

If `s, d` satisfy `multiplicityBound s d C K a` with `1 ≤ a ≤ 2`, and `C ^ ω(b) ≤ W` for `b ≤ Y`, then at most
`K W Y²` primes of `s` have order `≤ Y`; the `n ≤ X` divisible by one of them that exceeds `L` are at most
`K W Y² · X / L`. With `Y = B^h`, `L = B^(2h+1)` this is `K W X / B`.
-/

noncomputable section

namespace PerrinI.Rankin

open Finset

theorem card_small_order_primes (s : Finset ℕ) (d : ℕ → ℕ) (C : ℕ) (K a W Y : ℝ)
    (hd : ∀ p ∈ s, 0 < d p) (hm : multiplicityBound s d C K a)
    (hK : 0 ≤ K) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hY : 1 ≤ Y)
    (hW : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ Y → (C : ℝ) ^ b.primeFactors.card ≤ W) :
    ((s.filter (fun p => (d p : ℝ) ≤ Y)).card : ℝ) ≤ K * W * Y ^ 2 := by
  classical
  set k := ⌊Y⌋₊ with hk
  have hsub : s.filter (fun p => (d p : ℝ) ≤ Y) ⊆
      (Icc 1 k).biUnion (fun b => s.filter (fun p => d p = b)) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_biUnion]
    refine ⟨d p, ?_, ?_⟩
    · rw [mem_Icc]
      exact ⟨hd p hp.1, Nat.le_floor hp.2⟩
    · rw [mem_filter]; exact ⟨hp.1, rfl⟩
  have hW0 : 0 ≤ W := (pow_nonneg (Nat.cast_nonneg C) _).trans (hW 1 one_pos (by simpa using hY))
  have hterm : ∀ b ∈ Icc 1 k, (((s.filter (fun p => d p = b)).card : ℕ) : ℝ) ≤ K * W * Y := by
    intro b hb
    rw [mem_Icc] at hb
    have hb0 : 0 < b := hb.1
    have hbY : (b : ℝ) ≤ Y := (Nat.cast_le.mpr hb.2).trans (Nat.floor_le (by linarith))
    have h1 := hm b hb0
    have hpow : (b : ℝ) ^ (a - 1) ≤ Y := by
      calc (b : ℝ) ^ (a - 1) ≤ Y ^ (a - 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg b) hbY (by linarith)
        _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
        _ = Y := Real.rpow_one Y
    calc (((s.filter (fun p => d p = b)).card : ℕ) : ℝ)
        ≤ K * (C : ℝ) ^ b.primeFactors.card * (b : ℝ) ^ (a - 1) := h1
      _ ≤ K * W * Y := by
          have hc := hW b hb0 hbY
          have hp0 : 0 ≤ (b : ℝ) ^ (a - 1) := Real.rpow_nonneg (Nat.cast_nonneg b) _
          have hC0 : 0 ≤ (C : ℝ) ^ b.primeFactors.card := pow_nonneg (Nat.cast_nonneg C) _
          calc K * (C : ℝ) ^ b.primeFactors.card * (b : ℝ) ^ (a - 1)
              ≤ K * W * (b : ℝ) ^ (a - 1) := by gcongr
            _ ≤ K * W * Y := by gcongr
  have hcard : ((s.filter (fun p => (d p : ℝ) ≤ Y)).card : ℝ) ≤
      ∑ b ∈ Icc 1 k, (((s.filter (fun p => d p = b)).card : ℕ) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hkY : (k : ℝ) ≤ Y := Nat.floor_le (by linarith)
  calc ((s.filter (fun p => (d p : ℝ) ≤ Y)).card : ℝ)
      ≤ ∑ b ∈ Icc 1 k, (((s.filter (fun p => d p = b)).card : ℕ) : ℝ) := hcard
    _ ≤ ∑ _b ∈ Icc 1 k, K * W * Y := sum_le_sum hterm
    _ = (k : ℝ) * (K * W * Y) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ Y * (K * W * Y) := by
        apply mul_le_mul_of_nonneg_right hkY
        have : 0 ≤ K * W := mul_nonneg hK hW0
        nlinarith
    _ = K * W * Y ^ 2 := by ring

theorem multiples_card (N : Finset ℕ) (ℓ : ℕ) (X : ℝ) (hℓ : 0 < ℓ) (hX : 0 ≤ X)
    (hN : ∀ n ∈ N, 0 < n ∧ (n : ℝ) ≤ X) :
    ((N.filter (fun n => ℓ ∣ n)).card : ℝ) ≤ X / ℓ := by
  classical
  have hℓr : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set k := ⌊X / ℓ⌋₊ with hk
  have hmaps : ∀ n ∈ N.filter (fun n => ℓ ∣ n), n / ℓ ∈ Icc 1 k := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hn0, hnX⟩ := hN n hn.1
    obtain ⟨c, rfl⟩ := hn.2
    rw [Nat.mul_div_cancel_left c hℓ, mem_Icc]
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at hn0
      · exact h
    refine ⟨hc, Nat.le_floor ?_⟩
    rw [le_div_iff₀ hℓr]
    push_cast at hnX
    linarith [mul_comm (ℓ : ℝ) (c : ℝ)]
  have hinj : Set.InjOn (fun n => n / ℓ) (N.filter (fun n => ℓ ∣ n) : Set ℕ) := by
    intro n hn n' hn' heq
    simp only [coe_filter, Set.mem_setOf_eq] at hn hn'
    simp only at heq
    rw [← Nat.mul_div_cancel' hn.2, ← Nat.mul_div_cancel' hn'.2, heq]
  have h1 := card_le_card_of_injOn (fun n => n / ℓ) hmaps hinj
  rw [Nat.card_Icc] at h1
  have hX0 : 0 ≤ X / ℓ := div_nonneg hX hℓr.le
  calc ((N.filter (fun n => ℓ ∣ n)).card : ℝ) ≤ ((k + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = k := by simp
    _ ≤ X / ℓ := Nat.floor_le hX0

/-- **Family C.** -/
theorem family_C_bound (N s : Finset ℕ) (d : ℕ → ℕ) (C : ℕ) (K a W X Y L : ℝ)
    (hd : ∀ p ∈ s, 0 < d p) (hm : multiplicityBound s d C K a)
    (hK : 0 ≤ K) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hY : 1 ≤ Y) (hL : 0 < L) (hX0 : 0 ≤ X)
    (hW : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ Y → (C : ℝ) ^ b.primeFactors.card ≤ W)
    (hN : ∀ n ∈ N, 0 < n ∧ (n : ℝ) ≤ X)
    (hC : ∀ n ∈ N, ∃ ℓ ∈ s, ℓ ∣ n ∧ L < (ℓ : ℝ) ∧ (d ℓ : ℝ) ≤ Y) :
    (N.card : ℝ) ≤ K * W * Y ^ 2 * (X / L) := by
  classical
  set I := s.filter (fun ℓ : ℕ => L < (ℓ : ℝ) ∧ (d ℓ : ℝ) ≤ Y) with hI
  have hcov : ∀ n ∈ N, ∃ ℓ ∈ I, n ∈ N.filter (fun n => ℓ ∣ n) := by
    intro n hn
    obtain ⟨ℓ, hℓs, hℓn, hLℓ, hdY⟩ := hC n hn
    exact ⟨ℓ, by rw [hI, mem_filter]; exact ⟨hℓs, hLℓ, hdY⟩, by rw [mem_filter]; exact ⟨hn, hℓn⟩⟩
  have h1 := card_cover_real N I (fun ℓ => N.filter (fun n => ℓ ∣ n)) hcov
  have h2 : ∀ ℓ ∈ I, (((N.filter (fun n => ℓ ∣ n)).card : ℕ) : ℝ) ≤ X / L := by
    intro ℓ hℓ
    rw [hI, mem_filter] at hℓ
    have hℓ0 : 0 < ℓ := by
      have : (0 : ℝ) < ℓ := lt_trans hL hℓ.2.1
      exact_mod_cast this
    calc (((N.filter (fun n => ℓ ∣ n)).card : ℕ) : ℝ) ≤ X / ℓ := multiples_card N ℓ X hℓ0 hX0 hN
      _ ≤ X / L := div_le_div_of_nonneg_left hX0 hL hℓ.2.1.le
  have hIcard : (I.card : ℝ) ≤ K * W * Y ^ 2 := by
    have hsub : I ⊆ s.filter (fun p => (d p : ℝ) ≤ Y) := by
      intro ℓ hℓ
      rw [hI, mem_filter] at hℓ
      rw [mem_filter]; exact ⟨hℓ.1, hℓ.2.2⟩
    exact (by exact_mod_cast card_le_card hsub : (I.card : ℝ) ≤ _).trans
      (card_small_order_primes s d C K a W Y hd hm hK ha1 ha2 hY hW)
  calc (N.card : ℝ) ≤ ∑ ℓ ∈ I, (((N.filter (fun n => ℓ ∣ n)).card : ℕ) : ℝ) := h1
    _ ≤ ∑ _ℓ ∈ I, X / L := sum_le_sum h2
    _ = (I.card : ℝ) * (X / L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * W * Y ^ 2 * (X / L) := by
        apply mul_le_mul_of_nonneg_right hIcard
        exact div_nonneg hX0 hL.le


/-- A prime factor `ℓ > X/B` of a composite `n ≤ X` has order `d ℓ ≤ B^h`: `n = kℓ` with `2 ≤ k < B` and `d ℓ ∣ k^h - 1`. -/
theorem large_prime_small_order (n ℓ h : ℕ) (d : ℕ → ℕ) (X B : ℝ) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hn1 : 1 < n) (hnp : ¬ n.Prime) (hnX : (n : ℝ) ≤ X) (hℓ : ℓ.Prime) (hℓn : ℓ ∣ n) (hℓT : X / B < ℓ)
    (hd0 : 0 < d ℓ) (hdℓ : d ℓ ∣ ℓ ^ h - 1) (hdn : d ℓ ∣ n ^ h - 1) :
    (d ℓ : ℝ) ≤ B ^ h := by
  obtain ⟨k, rfl⟩ := hℓn
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn1
  have hk1 : k ≠ 1 := by rintro rfl; simp at hnp; exact hnp hℓ
  have hk2 : 2 ≤ k := by omega
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hkB : (k : ℝ) < B := by
    have h1 : (ℓ : ℝ) * k ≤ X := by exact_mod_cast hnX
    have h2 : X < B * ℓ := by rw [div_lt_iff₀ (by linarith)] at hℓT; linarith
    nlinarith
  -- d ∣ k^h - 1 (in ℤ)
  have hℓh : 1 ≤ ℓ ^ h := Nat.one_le_pow _ _ hℓ.pos
  have hnh : 1 ≤ (ℓ * k) ^ h := Nat.one_le_pow _ _ (by positivity)
  have hkh : 1 ≤ k ^ h := Nat.one_le_pow _ _ (by omega)
  have z1 : (d ℓ : ℤ) ∣ (ℓ : ℤ) ^ h - 1 := by
    have := Int.natCast_dvd_natCast.mpr hdℓ; push_cast [hℓh] at this; exact this
  have z2 : (d ℓ : ℤ) ∣ ((ℓ : ℤ) * k) ^ h - 1 := by
    have := Int.natCast_dvd_natCast.mpr hdn; push_cast [hnh] at this; exact this
  have z3 : (d ℓ : ℤ) ∣ (k : ℤ) ^ h - 1 := by
    have e : (k : ℤ) ^ h - 1 = (((ℓ : ℤ) * k) ^ h - 1) - (k : ℤ) ^ h * ((ℓ : ℤ) ^ h - 1) := by ring
    rw [e]; exact dvd_sub z2 (Dvd.dvd.mul_left z1 _)
  have z4 : d ℓ ∣ k ^ h - 1 := by
    have : ((k ^ h - 1 : ℕ) : ℤ) = (k : ℤ) ^ h - 1 := by push_cast [hkh]; ring
    exact Int.natCast_dvd_natCast.mp (this ▸ z3)
  have hpos : 0 < k ^ h - 1 := by
    have : 2 ≤ k ^ h := le_trans hk2 (Nat.le_self_pow (by omega) k)
    omega
  have hle : d ℓ ≤ k ^ h - 1 := Nat.le_of_dvd hpos z4
  have hle' : (d ℓ : ℝ) ≤ (k : ℝ) ^ h := by
    have : (d ℓ : ℝ) ≤ ((k ^ h - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    have h2 : ((k ^ h - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ h := by
      have : k ^ h - 1 ≤ k ^ h := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  exact hle'.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) hkB.le h)

/-- **Family C witness.** If the maximal divisor `m ≤ X/B` of `n` is at most `X/B^(2h+2)`, some prime `ℓ ∣ n` has
`ℓ > B^(2h+1)` and `d ℓ ≤ B^h`, provided every prime factor `q ≤ X/B` has `d q < B` (we are outside family A). -/
theorem family_C_witness (n m h : ℕ) (d : ℕ → ℕ) (X B : ℝ) (hB : 1 ≤ B) (hh : 1 ≤ h) (hX : 0 < X)
    (hn1 : 1 < n) (hnp : ¬ n.Prime) (hnX : (n : ℝ) ≤ X) (hnT : X / B < n)
    (hmn : m ∣ n) (hm0 : 0 < m) (hmZ : (m : ℝ) ≤ X / B ^ (2 * h + 2))
    (hmax : ∀ m' ∈ n.divisors, (m' : ℝ) ≤ X / B → m' ≤ m)
    (hd : ∀ q ∈ n.primeFactors, 0 < d q ∧ d q ∣ q ^ h - 1 ∧ d q ∣ n ^ h - 1)
    (hA : ∀ q ∈ n.primeFactors, (q : ℝ) ≤ X / B → (d q : ℝ) < B) :
    ∃ ℓ ∈ n.primeFactors, B ^ (2 * h + 1) < (ℓ : ℝ) ∧ (d ℓ : ℝ) ≤ B ^ h := by
  have hB0 : 0 < B := by linarith
  have hn0 : n ≠ 0 := by omega
  -- m < n
  have hBpow : B ≤ B ^ (2 * h + 2) := le_self_pow₀ hB (by omega)
  have hmT : (m : ℝ) ≤ X / B := hmZ.trans (div_le_div_of_nonneg_left hX.le hB0 hBpow)
  have hmn' : m < n := by
    have : (m : ℝ) < n := lt_of_le_of_lt hmT hnT
    exact_mod_cast this
  obtain ⟨c, hc⟩ := hmn
  have hc1 : c ≠ 1 := by rintro rfl; omega
  have hc0 : c ≠ 0 := by rintro rfl; omega
  set ℓ := c.minFac with hℓdef
  have hℓp : ℓ.Prime := Nat.minFac_prime hc1
  have hℓc : ℓ ∣ c := Nat.minFac_dvd c
  have hℓn : ℓ ∣ n := hc ▸ Dvd.dvd.mul_left hℓc m
  have hℓmem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓp, hℓn, hn0⟩
  refine ⟨ℓ, hℓmem, ?_, ?_⟩
  · -- m ℓ ∣ n and m ℓ > m, so m ℓ > X/B by maximality
    have hmℓ : m * ℓ ∣ n := hc ▸ Nat.mul_dvd_mul_left m hℓc
    have hmℓT : X / B < (m : ℝ) * ℓ := by
      by_contra hle
      push_neg at hle
      have := hmax (m * ℓ) (Nat.mem_divisors.mpr ⟨hmℓ, hn0⟩) (by exact_mod_cast hle)
      have h2 : m < m * ℓ := lt_mul_of_one_lt_right hm0 hℓp.one_lt
      omega
    by_contra hle
    push_neg at hle
    have hm0r : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (m : ℝ) * ℓ ≤ (X / B ^ (2 * h + 2)) * B ^ (2 * h + 1) :=
      mul_le_mul hmZ hle (Nat.cast_nonneg ℓ) (by positivity)
    have h2 : (X / B ^ (2 * h + 2)) * B ^ (2 * h + 1) = X / B := by
      rw [show 2 * h + 2 = (2 * h + 1) + 1 by ring, pow_succ]
      field_simp
    linarith
  · by_cases hsmall : (ℓ : ℝ) ≤ X / B
    · exact (hA ℓ hℓmem hsmall).le.trans (le_self_pow₀ hB (by omega))
    · push_neg at hsmall
      obtain ⟨h0, h1, h2⟩ := hd ℓ hℓmem
      exact large_prime_small_order n ℓ h d X B hB hh hn1 hnp hnX hℓp hℓn hsmall h0 h1 h2

end PerrinI.Rankin

end

#print axioms PerrinI.Rankin.card_small_order_primes
#print axioms PerrinI.Rankin.multiples_card
#print axioms PerrinI.Rankin.family_C_bound
#print axioms PerrinI.Rankin.large_prime_small_order
#print axioms PerrinI.Rankin.family_C_witness
