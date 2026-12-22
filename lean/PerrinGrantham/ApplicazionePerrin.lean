module

public import PerrinGrantham.PeriodoTraccia
public import PerrinGrantham.IpotesiD
public import PerrinGrantham.MasterRankin

@[expose] public section

set_option autoImplicit false

/-!
# Applying the counting machine to Perrin, part 1: the intrinsic order is the order of a cycled root

If, in a field of characteristic `p`, the three distinct roots of `T³ - T - 1` are cycled by `t ↦ t ^ n`, then
`intrinsicOrder p = orderOf x`, and it divides `p ^ 3 - 1` and `n ^ 2 + n + 1` (hence `n ^ 3 - 1`), so it is odd.
-/

namespace PerrinI

section Field

variable {K : Type*} [Field K]

theorem root_ne_zero (x : K) (hx : x ^ 3 = x + 1) : x ≠ 0 := by
  rintro rfl; norm_num at hx

theorem intrinsicOrder_eq_orderOf (p n : ℕ) [Fact p.Prime] [CharP K p] (x y z : K)
    (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : x ^ n = y) (hcy : y ^ n = z) (hcz : z ^ n = x) :
    intrinsicOrder p = orderOf x := by
  have hp := (Fact.out : p.Prime)
  have hx0 := root_ne_zero x hx
  -- x ^ (p^3 - 1) = 1, so x has finite positive order
  have hfrob := frob_cube p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
  have hpow : x ^ (p ^ 3 - 1) = 1 := by
    have : x ^ (p ^ 3 - 1) * x = x * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp3, hfrob, mul_one]
    exact mul_left_cancel₀ hx0 (by rw [mul_comm]; exact this)
  have hpos : 0 < p ^ 3 - 1 := by
    have : 2 ≤ p := hp.two_le
    have : 8 ≤ p ^ 3 := by calc 8 = 2 ^ 3 := by norm_num
                              _ ≤ p ^ 3 := Nat.pow_le_pow_left this 3
    omega
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, hpow⟩
  have hd0 : 0 < orderOf x := hfin.orderOf_pos
  -- powers of the other roots
  have hall : ∀ m, x ^ m = 1 → x ^ m = 1 ∧ y ^ m = 1 ∧ z ^ m = 1 := by
    intro m hm
    have hym : y ^ m = 1 := by
      calc y ^ m = (x ^ n) ^ m := by rw [hcx]
        _ = (x ^ m) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [hm, one_pow]
    have hzm : z ^ m = 1 := by
      calc z ^ m = (y ^ n) ^ m := by rw [hcy]
        _ = (y ^ m) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [hym, one_pow]
    exact ⟨hm, hym, hzm⟩
  have htd : TracePeriod p (orderOf x) := by
    obtain ⟨h1, h2, h3⟩ := hall _ (pow_orderOf_eq_one x)
    exact tracePeriod_of_powers p _ x y z hx hy hz hxy hxz hyz h1 h2 h3
  have hle : intrinsicOrder p ≤ orderOf x := intrinsicOrder_min p _ hd0 htd
  obtain ⟨hipos, hit⟩ := intrinsicOrder_spec p ⟨_, hd0, htd⟩
  have hxi : x ^ intrinsicOrder p = 1 := (powers_of_tracePeriod p _ x y z hx hy hz hxy hxz hyz hit).1
  have hdvd : orderOf x ∣ intrinsicOrder p := orderOf_dvd_of_pow_eq_one hxi
  exact le_antisymm hle (Nat.le_of_dvd hipos hdvd)

theorem intrinsicOrder_dvd_p3 (p n : ℕ) [Fact p.Prime] [CharP K p] (x y z : K)
    (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : x ^ n = y) (hcy : y ^ n = z) (hcz : z ^ n = x) :
    intrinsicOrder p ∣ p ^ 3 - 1 := by
  rw [intrinsicOrder_eq_orderOf p n x y z hx hy hz hxy hxz hyz hcx hcy hcz]
  apply orderOf_dvd_of_pow_eq_one
  have hp := (Fact.out : p.Prime)
  have hx0 := root_ne_zero x hx
  have hfrob := frob_cube p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
  have : x ^ (p ^ 3 - 1) * x = x * 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp3, hfrob, mul_one]
  exact mul_left_cancel₀ hx0 (by rw [mul_comm]; exact this)

theorem intrinsicOrder_dvd_cycle (p n : ℕ) [Fact p.Prime] [CharP K p] (x y z : K)
    (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : x ^ n = y) (hcy : y ^ n = z) (hcz : z ^ n = x) :
    intrinsicOrder p ∣ n ^ 2 + n + 1 := by
  rw [intrinsicOrder_eq_orderOf p n x y z hx hy hz hxy hxz hyz hcx hcy hcz]
  exact orderOf_dvd_of_pow_eq_one (cycle_norm_one n x y z hx hy hz hxy hxz hyz hcx hcy)

/-- Consequently the intrinsic order divides `n ^ 3 - 1` and is odd. -/
theorem intrinsicOrder_dvd_cube_and_odd (p n : ℕ) [Fact p.Prime] [CharP K p] (x y z : K)
    (hx : x ^ 3 = x + 1) (hy : y ^ 3 = y + 1) (hz : z ^ 3 = z + 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcx : x ^ n = y) (hcy : y ^ n = z) (hcz : z ^ n = x) :
    intrinsicOrder p ∣ n ^ 3 - 1 ∧ Odd (intrinsicOrder p) := by
  have h := intrinsicOrder_dvd_cycle p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  constructor
  · have e : n ^ 3 - 1 = (n - 1) * (n ^ 2 + n + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp
      · zify [Nat.one_le_pow 3 n h0, h0]; ring
    rw [e]; exact Dvd.dvd.mul_left h _
  · have hodd : Odd (n ^ 2 + n + 1) := by
      have : Even (n ^ 2 + n) := by
        have : n ^ 2 + n = n * (n + 1) := by ring
        rw [this]; exact Nat.even_mul_succ_self n
      exact this.add_one
    exact Odd.of_dvd_nat hodd h

end Field

end PerrinI

#print axioms PerrinI.intrinsicOrder_eq_orderOf
#print axioms PerrinI.intrinsicOrder_dvd_p3
#print axioms PerrinI.intrinsicOrder_dvd_cube_and_odd

/-! ## Part 2: the hypotheses of the master lemma hold for Perrin (h = 3, C = 3, K = 17, a = 3/2) -/

namespace PerrinI

open Finset

/-- In some field of characteristic `p`, the three distinct roots of `T³ - T - 1` are cycled by `t ↦ t ^ n`. -/
def CycleWitness (p n : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K),
    x ^ 3 = x + 1 ∧ y ^ 3 = y + 1 ∧ z ^ 3 = z + 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    x ^ n = y ∧ y ^ n = z ∧ z ^ n = x

theorem pow_mod_of_pow_eq_one' {M : Type*} [Monoid M] (y : M) (b n : ℕ) (hb : y ^ b = 1) :
    y ^ (n % b) = y ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n b, pow_add, pow_mul, hb, one_pow, one_mul]

theorem cycled_props (p n : ℕ) (hp : p.Prime) (hw : CycleWitness p n) :
    0 < intrinsicOrder p ∧ intrinsicOrder p ∣ p ^ 3 - 1 ∧ intrinsicOrder p ∣ n ^ 3 - 1 ∧
      Odd (intrinsicOrder p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, x, y, z, hx, hy, hz, hxy, hxz, hyz, hcx, hcy, hcz⟩ := hw
  have h1 := intrinsicOrder_dvd_p3 p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  obtain ⟨h2, h3⟩ := intrinsicOrder_dvd_cube_and_odd p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  exact ⟨h3.pos, h1, h2, h3⟩

/-- The reduced witness required by `hyp_perrin_d` at `d = intrinsicOrder p`. -/
theorem reduced_witness (p n : ℕ) (hp : p.Prime) (hw : CycleWitness p n) :
    n % intrinsicOrder p < intrinsicOrder p ∧
    (intrinsicOrder p : ℤ) ∣ ((n % intrinsicOrder p : ℕ) : ℤ) ^ 2 + (n % intrinsicOrder p : ℕ) + 1 ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K),
      x ^ 3 = x + 1 ∧ y ^ 3 = y + 1 ∧ z ^ 3 = z + 1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ^ (n % intrinsicOrder p) = y ∧ y ^ (n % intrinsicOrder p) = z ∧ z ^ (n % intrinsicOrder p) = x ∧
      x ^ intrinsicOrder p = 1 ∧ y ^ intrinsicOrder p = 1 ∧ z ^ intrinsicOrder p = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpos := (cycled_props p n hp hw).1
  obtain ⟨K, iK, cK, x, y, z, hx, hy, hz, hxy, hxz, hyz, hcx, hcy, hcz⟩ := hw
  set b := intrinsicOrder p with hb
  have hbx : b = orderOf x := intrinsicOrder_eq_orderOf p n x y z hx hy hz hxy hxz hyz hcx hcy hcz
  have hx1 : x ^ b = 1 := by rw [hbx]; exact pow_orderOf_eq_one x
  have hy1 : y ^ b = 1 := by
    calc y ^ b = (x ^ n) ^ b := by rw [hcx]
      _ = (x ^ b) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := by rw [hx1, one_pow]
  have hz1 : z ^ b = 1 := by
    calc z ^ b = (y ^ n) ^ b := by rw [hcy]
      _ = (y ^ b) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 1 := by rw [hy1, one_pow]
  have ex : x ^ (n % b) = y := by rw [pow_mod_of_pow_eq_one' x b n hx1, hcx]
  have ey : y ^ (n % b) = z := by rw [pow_mod_of_pow_eq_one' y b n hy1, hcy]
  have ez : z ^ (n % b) = x := by rw [pow_mod_of_pow_eq_one' z b n hz1, hcz]
  refine ⟨Nat.mod_lt _ hpos, ?_, K, iK, cK, x, y, z, hx, hy, hz, hxy, hxz, hyz, ex, ey, ez, hx1, hy1, hz1⟩
  have hd := intrinsicOrder_dvd_cycle p (n % b) x y z hx hy hz hxy hxz hyz ex ey ez
  rw [← hb] at hd
  have := Int.natCast_dvd_natCast.mpr hd
  push_cast at this
  exact this

/-- **multiplicityBound for Perrin**: at most `17 · 3^ω(b) · √b` cycled primes have intrinsic order `b`. -/
theorem perrin_multiplicity (s : Finset ℕ) (wit : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ CycleWitness p (wit p)) :
    Rankin.multiplicityBound s intrinsicOrder 3 17 (3 / 2) := by
  classical
  intro b hb
  haveI : NeZero b := ⟨hb.ne'⟩
  set S := s.filter (fun p => intrinsicOrder p = b) with hS
  have hexp : (b : ℝ) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt b := by
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hexp]
  by_cases hodd : Odd b
  · have h1 := hyp_perrin_d b S (fun p => wit p % b) (by
      intro p hp
      rw [hS, mem_filter] at hp
      obtain ⟨hpr, hw⟩ := hs p hp.1
      have r := reduced_witness p (wit p) hpr hw
      rw [hp.2] at r
      exact ⟨hpr, r.1, r.2.1, r.2.2⟩)
    have h2 := rootsCount_le 3 (by norm_num) b hb hodd
    have h3 : S.card ≤ 3 ^ b.primeFactors.card * (15 * Nat.sqrt b + 2) :=
      h1.trans (Nat.mul_le_mul_right _ h2)
    have h3r : (S.card : ℝ) ≤ (3 : ℝ) ^ b.primeFactors.card * (15 * (Nat.sqrt b : ℝ) + 2) := by
      exact_mod_cast h3
    have hsq : ((Nat.sqrt b : ℕ) : ℝ) ≤ Real.sqrt b := Real.nat_sqrt_le_real_sqrt
    have hone : 1 ≤ Real.sqrt b := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hb)
    have hA : 0 ≤ (3 : ℝ) ^ b.primeFactors.card := by positivity
    have hB : 15 * (Nat.sqrt b : ℝ) + 2 ≤ 17 * Real.sqrt b := by linarith
    calc (S.card : ℝ) ≤ (3 : ℝ) ^ b.primeFactors.card * (15 * (Nat.sqrt b : ℝ) + 2) := h3r
      _ ≤ (3 : ℝ) ^ b.primeFactors.card * (17 * Real.sqrt b) := mul_le_mul_of_nonneg_left hB hA
      _ = 17 * ((3 : ℕ) : ℝ) ^ b.primeFactors.card * Real.sqrt b := by push_cast; ring
  · have hempty : S = ∅ := by
      rw [hS, filter_eq_empty_iff]
      intro p hp hpb
      obtain ⟨hpr, hw⟩ := hs p hp
      exact hodd (hpb ▸ (cycled_props p (wit p) hpr hw).2.2.2)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

theorem orderLcm_odd (s : Finset ℕ) (hodd : ∀ p ∈ s, Odd (intrinsicOrder p)) (b : ℕ)
    (hb : b ∣ Rankin.orderLcm s intrinsicOrder) : Odd b := by
  classical
  by_contra hne
  have h2b : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
  have hL : Rankin.orderLcm s intrinsicOrder ∣ ∏ p ∈ s, intrinsicOrder p :=
    Finset.lcm_dvd (fun p hp => Finset.dvd_prod_of_mem intrinsicOrder hp)
  have h2 : 2 ∣ ∏ p ∈ s, intrinsicOrder p := h2b.trans (hb.trans hL)
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
  obtain ⟨k, hk⟩ := hodd p hp
  obtain ⟨m, hm⟩ := hdp
  omega

/-- **rootBlockBound for Perrin**: on the odd divisors of the order lcm, at most `3 ^ ω(b)` cube roots of unity
per block of length `b`. -/
theorem perrin_rootBlock (s : Finset ℕ) (hodd : ∀ p ∈ s, Odd (intrinsicOrder p)) :
    Rankin.rootBlockBound (Rankin.orderLcm s intrinsicOrder) 3 3 := by
  classical
  intro b t hb hbD
  haveI : NeZero b := ⟨hb.ne'⟩
  have hbodd := orderLcm_odd s hodd b hbD
  have h1 := interval_roots_le b 3 t
  have h2 := rootsCount_le 3 (by norm_num) b hb hbodd
  have heq : (Finset.Ico t (t + b)).filter (fun x => x ^ 3 % b = 1 % b) =
      (Finset.Ico t (t + b)).filter (fun x : ℕ => ((x : ZMod b) ^ 3 = 1)) := by
    apply Finset.filter_congr
    intro x _
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one]
  rw [heq]
  exact_mod_cast h1.trans h2

/-- Cycle composites: composite `n > 1` such that at every prime `p ∣ n` the roots are cycled by `n`. -/
def CycleComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, CycleWitness p n

/-- **Rarity of Perrin cycle composites, conditional on the master lemma.** -/
theorem perrin_rarity_of_master (hM : Rankin.MasterTarget) :
    ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ N : Finset ℕ,
      (∀ n ∈ N, CycleComposite n ∧ (n : ℝ) ≤ X) → (N.card : ℝ) ≤ Rankin.rate (3 / 2) X := by
  classical
  obtain ⟨X₀, hX₀, hall⟩ := hM 3 3 17 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨X₀, hX₀, fun X hX N hN => ?_⟩
  set s := N.biUnion (fun n => n.primeFactors) with hs
  have hmem : ∀ p ∈ s, p.Prime ∧ ∃ n, CycleWitness p n := by
    intro p hp
    rw [hs, mem_biUnion] at hp
    obtain ⟨n, hn, hpn⟩ := hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn, n, (hN n hn).1.2.2 p hpn⟩
  choose! wit hwit using fun p hp => (hmem p hp).2
  have hs' : ∀ p ∈ s, p.Prime ∧ CycleWitness p (wit p) := fun p hp => ⟨(hmem p hp).1, hwit p hp⟩
  have hodd : ∀ p ∈ s, Odd (intrinsicOrder p) := fun p hp =>
    (cycled_props p (wit p) (hs' p hp).1 (hs' p hp).2).2.2.2
  apply hall X hX s intrinsicOrder
  · intro p hp
    have c := cycled_props p (wit p) (hs' p hp).1 (hs' p hp).2
    exact ⟨(hs' p hp).1, c.1, c.2.1⟩
  · exact perrin_multiplicity s wit hs'
  · exact perrin_rootBlock s hodd
  · intro n hn
    obtain ⟨⟨h1, h2, h3⟩, hX'⟩ := hN n hn
    refine ⟨h1, h2, hX', ?_, ?_⟩
    · intro p hp
      rw [hs, mem_biUnion]
      exact ⟨n, hn, hp⟩
    · intro p hp
      exact (cycled_props p n (Nat.prime_of_mem_primeFactors hp) (h3 p hp)).2.2.1

end PerrinI

#print axioms PerrinI.perrin_multiplicity
#print axioms PerrinI.perrin_rootBlock
#print axioms PerrinI.perrin_rarity_of_master
