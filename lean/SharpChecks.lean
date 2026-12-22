module

public import SharpFinal
public import PerrinGrantham.PerrinRarita

@[expose] public section
set_option autoImplicit false

namespace PerrinI.Sharp

open Finset

/-- Direct interpretation without the period of the integer trace. -/
theorem mem_exact {p d : ℕ} : p ∈ primesAt d ↔ p.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (x y z : K) (w : ℕ),
      x^3 = x+1 ∧ y^3 = y+1 ∧ z^3 = z+1 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x^w = y ∧ y^w = z ∧ z^w = x ∧ orderOf x = d ∧ orderOf y = d ∧ orderOf z = d := by
  constructor
  · rintro ⟨hp,he,w,K,ik,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨hp,K,ik,cp,x,y,z,w,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz,?_,?_,?_⟩
    · exact (intrinsicOrder_eq_orderOf p w x y z hx hy hz hxy hxz hyz cx cy cz).symm.trans he
    · exact (intrinsicOrder_eq_orderOf p w y z x hy hz hx hyz hxy.symm hxz.symm cy cz cx).symm.trans he
    · exact (intrinsicOrder_eq_orderOf p w z x y hz hx hy hxz.symm hyz.symm hxy cz cx cy).symm.trans he
  · rintro ⟨hp,K,ik,cp,x,y,z,w,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz,he,_,_⟩
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨hp,(intrinsicOrder_eq_orderOf p w x y z hx hy hz hxy hxz hyz cx cy cz).trans he,
      w,K,ik,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,cx,cy,cz⟩

theorem signature_exclusion {n p : ℕ} (hn : PerrinSignatureI n) (hp : p ∈ n.primeFactors) :
    intrinsicOrder p ≠ 91 := by
  intro e
  exact no91 ⟨Nat.prime_of_mem_primeFactors hp,e,n,(signatureI_cycleComposite n hn).2.2 p hp⟩

private theorem next3 {K : Type} [Field K] [CharP K 3] (x y z : K)
    (hx : x^3 = x+1) (hy : y^3 = y+1) (hz : z^3 = z+1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (cx : x^3 = y) :
    y^3 = z ∧ z^3 = x := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have t : (2:K) ≠ 0 := by
    have e : ((2:ℕ):K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 3 2).mp (by decide)
    simpa using e
  have cy : y^3 = z := by
    rcases root_mem_three x y z (y^3) hx hy hz hxy hxz hyz (frob_root 3 y hy) with h|h|h
    · exfalso
      apply t
      linear_combination h - hy + cx - hx
    · exfalso
      exact one_ne_zero (show (1:K)=0 by linear_combination h - hy)
    · exact h
  have t3 : (3:K) = 0 := by
    simpa using (CharP.cast_eq_zero_iff K 3 3).mpr (dvd_refl _)
  exact ⟨cy, by linear_combination hz + hy + hx - cx - cy + t3⟩

/-- Non-vacuity: 3 is a prime in the exact fibre at 13, not a signature-I composite. -/
theorem three_at_thirteen : 3 ∈ primesAt 13 := by
  obtain ⟨K,ik,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ :=
    exists_three_roots 3 (by decide) (by decide)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc : CycleWitness 3 3 := by
    rcases root_mem_three x y z (x^3) hx hy hz hxy hxz hyz (frob_root 3 x hx) with h|h|h
    · exfalso
      exact one_ne_zero (show (1:K)=0 by linear_combination h - hx)
    · exact ⟨K,ik,cp,x,y,z,hx,hy,hz,hxy,hxz,hyz,h,next3 x y z hx hy hz hxy hxz hyz h⟩
    · exact ⟨K,ik,cp,x,z,y,hx,hz,hy,hxz,hxy,hyz.symm,h,next3 x z y hx hz hy hxz hxy hyz.symm h⟩
  have f : Fibre (intrinsicOrder 3) 3 := ⟨by decide,rfl,3,hc⟩
  have h7 := (fibre_structure f).1
  obtain ⟨L,il,cl,u,v,t,hu,hv,ht,huv,hut,hvt,cu,cv,ct⟩ := hc
  have e : intrinsicOrder 3 ∣ 13 := intrinsicOrder_dvd_cycle 3 3 u v t hu hv ht huv hut hvt cu cv ct
  exact ⟨by decide, ((show Nat.Prime 13 by decide).dvd_iff_eq (by omega)).mp e |>.symm,
    3,L,il,cl,u,v,t,hu,hv,ht,huv,hut,hvt,cu,cv,ct⟩

end PerrinI.Sharp

#print axioms PerrinI.Sharp.mem_exact
#print axioms PerrinI.Sharp.three_at_thirteen
#print axioms PerrinI.Sharp.signature_exclusion
