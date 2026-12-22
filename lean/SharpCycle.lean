module

public import SharpBox

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

/-- The order belongs to the prime, not to the choice of cycling exponent. -/
def Fibre (d p : ℕ) : Prop :=
  p.Prime ∧ intrinsicOrder p = d ∧ ∃ n, CycleWitness p n

theorem size_prime {d p : ℕ} (H : Fibre d p) : d.sqrt ≤ p := by
  obtain ⟨hp,he,n,K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩ := H
  have : Fact p.Prime := ⟨hp⟩
  have ord : d = orderOf x := he.symm.trans
    (intrinsicOrder_eq_orderOf p n x y z hx hy hz hxy hxz hyz cx cy cz)
  have bd : d ≤ p^2+p+1 := by
    have comm (a : K) : (a^p)^n = (a^n)^p := by rw [← pow_mul, ← pow_mul, mul_comm]
    rcases root_mem_three x y z (x^p) hx hy hz hxy hxz hyz (frob_root p x hx) with h|h|h
    · have hp1 := hp.one_lt
      have e : x^(p-1) = 1 := by
        apply mul_right_cancel₀ (root_ne_zero x hx)
        rw [← pow_succ, Nat.sub_add_cancel hp1.le, h, one_mul]
      rw [ord]
      have := Nat.le_of_dvd (by omega : 0 < p-1) (orderOf_dvd_of_pow_eq_one e)
      omega
    · have e : y^p = z := by rw [← cx, ← comm, h, cy]
      rw [← he]
      exact Nat.le_of_dvd (by omega) (intrinsicOrder_dvd_cycle p p x y z hx hy hz hxy hxz hyz h e
        (by rw [← cy, ← comm, e, cz]))
    · have f : y^p = x := by rw [← cx, ← comm, h, cz]
      have e : z^p = y := by rw [← cy, ← comm, f, cx]
      rw [← he]
      exact Nat.le_of_dvd (by omega) (intrinsicOrder_dvd_cycle p p x z y hx hz hy hxz hxy hyz.symm h e f)
  exact Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by simp only [Nat.succ_eq_add_one]; nlinarith [hp.pos]))

theorem reverse_cycle {p w : ℕ} (H : CycleWitness p w) : CycleWitness p (w^2) := by
  obtain ⟨K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩ := H
  refine ⟨K,iK,cp,x,z,y,hx,hz,hy,hxz,hxy,hyz.symm,?_,?_,?_⟩
  · rw [sq,pow_mul,cx,cy]
  · rw [sq,pow_mul,cz,cx]
  · rw [sq,pow_mul,cy,cz]

theorem reduce_cycle {p n : ℕ} (hp : p.Prime) (H : CycleWitness p n) :
    CycleWitness p (n % intrinsicOrder p) := by
  obtain ⟨_,_,K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz,_⟩ := reduced_witness p n hp H
  exact ⟨K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩

theorem trace_dvd {p d w a b : ℕ} (hp : p.Prime) (he : intrinsicOrder p = d)
    (H : CycleWitness p w) (hab : a ≡ b*w [MOD d]) (m : ℕ) :
    (p:ℤ) ∣ (P (m*a) : ℤ) - P (m*b) := by
  obtain ⟨_,_,K,iK,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz,dx,dy,dz⟩ :=
    reduced_witness p w hp H
  have eq : m*a ≡ (w % intrinsicOrder p)*(m*b) [MOD intrinsicOrder p] := by
    rw [← he] at hab
    have rr : w ≡ w % intrinsicOrder p [MOD intrinsicOrder p] := (Nat.mod_mod _ _).symm
    rw [show (w % intrinsicOrder p)*(m*b) = m*(b*(w % intrinsicOrder p)) by ring]
    exact (hab.trans (rr.mul_left b)).mul_left m
  have key : (P (m*a) : K) = P (m*b) := by
    rw [perrin_power_sum x y z hx hy hz hxy hxz hyz, perrin_power_sum x y z hx hy hz hxy hxz hyz,
      power_period x dx eq, power_period y dy eq, power_period z dz eq,
      cycle_power_sum x y z _ (m*b) cx cy cz]
  apply (CharP.intCast_eq_zero_iff K p _).mp
  push_cast
  rw [key, sub_self]

end PerrinI.Sharp

#print axioms PerrinI.Sharp.trace_dvd
#print axioms PerrinI.Sharp.size_prime
