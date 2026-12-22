module

public import PerrinGrantham.PerrinRarita

@[expose] public section

set_option autoImplicit false
set_option pp.funBinderTypes true

/-! Final audit: the statement as the kernel sees it, and every definition it depends on. -/

#check @PerrinI.perrin_signatureI_rarity
#print axioms PerrinI.perrin_signatureI_rarity
#print PerrinI.PerrinSignatureI
#print PerrinI.P
#print PerrinI.Q
#print PerrinI.Rankin.rate
#print PerrinI.Rankin.H
#print PerrinI.Rankin.v
#print PerrinI.Rankin.u
#check @PerrinI.Rankin.master_target_proved
#print PerrinI.Rankin.MasterTarget
#print axioms PerrinI.Rankin.master_target_proved
#print axioms PerrinI.Rankin.euler_target_proved

-- the recurrence values match Perrin's sequence A001608 and its reversal
example : (List.range 12).map PerrinI.P = [3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22] := by decide
example : (List.range 8).map PerrinI.Q = [3, -1, 1, 2, -3, 4, -2, -1] := by decide
