import MesaInside
import MesaUp
namespace E612.Mesa
open Harbor Endpoint
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem lowWing (hr : 65≤r) (hb : 1≤B) (f : Mesa.lit r A B)
    (gap : 21*r-7-2*A-B≤p+q-3) :
    wing r A B ≤29452500*(r-1)*max 0 (p+q-26) := by
  unfold Mesa.lit at f
  let t := max 0 (p+q-26)
  have dt : 0≤t := by unfold t;omega
  have := Int.mul_le_mul_of_nonneg_left (show boost r A B≤9094104*t-551433448 by unfold boost t;omega)
    (show 0≤3*r-1 by omega)
  have := Int.mul_nonneg (show 0≤29452500*(r-1)-(3*r-1)*9094104 by omega) dt
  have := Int.mul_nonneg (show 0≤29452500*(r-1) by omega) dt
  change wing r A B≤29452500*(r-1)*t
  unfold wing;grind

theorem chargeOne (a : Entry r L x y z R p q w) :
    tent r R z ≤47124000*(r-1)*max 0 (p-15) ∨
    tent r R z ≤29452500*(r-1)*max 0 (p+q-26) := by
  have hr:=a.hr;have l:=a.left;have d:=a.right
  have b:=a.start;have f:=a.finish;unfold Mesa.lit at b f
  have hw:=a.hw;have hz:=a.hz;have hq:=a.hq
  by_cases k : z≤R
  · have h := (arms hr k).2
    have tw : tent r R z=wedge r R z := by unfold tent;rw [ite_eq_left k]
    rw [tw]
    unfold Mesa.reserve at h
    by_cases t : 21*r-7-2*R-z≤p+q-3
    · right
      have := lowWing hr hz a.finish t
      omega
    left
    by_cases v : 75*r+77-7*(R+z)≤7*(p-1)
    · have v1 : bank r R z≤47124000*max 0 (p-15) := by unfold bank;omega
      have := Int.mul_le_mul_of_nonneg_left v1 (show 0≤r-3 by omega)
      have := Int.mul_nonneg (show 0≤2*47124000 by decide) (show 0≤max 0 (p-15) by omega)
      unfold wall at h;grind
    have b1 : 5*(R-z)≤max 0 (p-15) := by omega
    have := Int.mul_le_mul_of_nonneg_left b1 (show 0≤47124000*(r-1) by omega)
    have := Int.mul_nonneg (show 0≤5*47124000*(r-1)-(62832000*(3*r-1)+157080000) by omega)
        (show 0≤R-z by omega)
    grind
  have := (arms hr (show R≤z by omega)).1
  have := Int.mul_nonneg (show 0≤47124000*(r-1) by omega) (show 0≤max 0 (p-15) by omega)
  left;unfold tent;rw [ite_eq_right k];omega

theorem entryPrice (a : Entry r L x y z R p q w) :
    rate r*((tent r R z:Rat)/471240000)≤single 7 r x y z p q w := by
  obtain ⟨j,v,f⟩ := funded a
  have hr:=a.hr
  obtain ⟨he,e,b⟩:=scaling (r:=r) (by omega)
  have c : rate r*((r:Rat)-1)≤2 := by
    have := congrArg (fun t => t*eps r) e
    have := sq (eps r);unfold rate;grind
  rcases chargeOne a with h|h
  · have l : ((max 0 (p-15):Int):Rat)≤5*single 7 r x y z p q w := by
      by_cases d : 0≤p-15
      · rw [Int.max_eq_right d];grind
      rw [Int.max_eq_left (by omega)];grind
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) b
    have := Rat.mul_le_mul_of_nonneg_right c
      (Rat.intCast_le_intCast.mpr (show 0≤max 0 (p-15) by omega))
    grind
  have l : ((max 0 (p+q-26):Int):Rat)≤8*single 7 r x y z p q w := by
    by_cases d : 0≤p+q-26
    · rw [Int.max_eq_right d];grind
    rw [Int.max_eq_left (by omega)];grind
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) b
  have := Rat.mul_le_mul_of_nonneg_right c
    (Rat.intCast_le_intCast.mpr (show 0≤max 0 (p+q-26) by omega))
  grind
end E612.Mesa
