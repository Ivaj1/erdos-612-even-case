import NineBank
namespace E612.Nine
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

open Loop
def target (r p q w : Int) : Rat :=
   (denom r:Rat)*cost p q w

def Checked (p q w : Int) (c d : Rat) : Prop :=
    (p+q+w≤27 → rate p q w c d≤cost p q w) ∧
    (q≤13 → 28≤p+q+w → p+q+w≤64 → rate p q w c d≤cost p q w)

theorem unrestricted (s : Jump r L x y z R p q w)
    (h : Rates c d) (e : Checked p q w c d) :
    rate p q w c d≤cost p q w := by
  by_cases a : p+q+w≤27
  · exact e.1 a
  by_cases q0 : 14≤q
  · exact allHigh s.hp s.hw q0 (by omega) h
  by_cases b : p+q+w≤64
  · exact e.2 (by omega) (by omega) b
  exact allFar s.hp s.hw (below s).1 (by omega) (by omega) h

theorem border (s : Jump r L x y z R p q w) (hr : 100000≤r) (m0 : 28≤p+q+w) :
   4*(0-((p:Rat)+w-2*q))≤target r p q w ∧
   4*((r:Rat)*(2*((p:Rat)-w))/12-((p:Rat)+w-2*q))≤target r p q w ∧
   4*((r:Rat)*((q:Rat)+p-2*w)/12-((p:Rat)+w-2*q))≤target r p q w := by
  have hq:=(below s).1
  have :=s.hp; have :=s.hw
  have j : 2*(p-w)≤28*(p+q+w-27) := by
    by_cases m1 : p+q+w≤28
    · have l:=enough s.toWindow m1;unfold legal at l;omega
    omega
  have k : q+p-2*w≤25*(p+q+w-27) := by omega
  have r0:=show 0≤r by omega
  have j0:=Int.mul_le_mul_of_nonneg_left j r0
  have k0:=Int.mul_le_mul_of_nonneg_left k r0
  have y0:=Int.mul_nonneg (show 0≤r-100000 by omega) (show 0≤p+q+w-28 by omega)
  have basic : 0≤3*(r*(p+q+w-27)+9-q) ∧
       r*(2*(p-w))≤36*(r*(p+q+w-27)+9-q) ∧
       r*(q+p-2*w)≤36*(r*(p+q+w-27)+9-q) := by grind
  have a:=Rat.intCast_nonneg.mpr basic.1
  have b:=Rat.intCast_le_intCast.mpr basic.2.1
  have c:=Rat.intCast_le_intCast.mpr basic.2.2
  unfold target denom cost
  grind

inductive Atom (r p q w : Int) : Rat → Prop
  | plane {c d : Rat} (g : Rates c d) (localBound : Checked p q w c d) :
      Atom r p q w ((denom r:Rat)*rate p q w c d)
  | ramp {d : Rat} (d0 : 0≤d) (d1 : d≤1/2) (up : 28≤p+q+w) :
      Atom r p q w ((denom r:Rat)*rate p q w (-1/4) d)
  | easy (nonloss : 27≤p+q+w) : Atom r p q w 0
  | flat (up : 28≤p+q+w) : Atom r p q w (4*(0-((p:Rat)+w-2*q)))
  | first (up : 28≤p+q+w) :
      Atom r p q w (4*((r:Rat)*(2*((p:Rat)-w))/12-((p:Rat)+w-2*q)))
  | second (up : 28≤p+q+w) :
      Atom r p q w (4*((r:Rat)*((q:Rat)+p-2*w)/12-((p:Rat)+w-2*q)))

theorem valid (s : Jump r L x y z R p q w) (hr : 100000≤r)
    (a : Atom r p q w v) : v≤target r p q w := by
  have t:= Rat.intCast_nonneg.mpr (show 0≤denom r by unfold denom;omega)
  cases a with
  | plane z f => exact Rat.mul_le_mul_of_nonneg_left (unrestricted s z f) t
  | ramp d0 d1 up => exact Rat.mul_le_mul_of_nonneg_left (cheapWing s d0 d1 up) t
  | easy e => exact Rat.mul_nonneg t (Rat.intCast_nonneg.mpr (by omega))
  | flat e => exact (border s hr e).1
  | first e => exact (border s hr e).2.1
  | second e => exact (border s hr e).2.2

inductive Split (r p q w : Int) : Rat → Rat → Prop
  | one {v e : Rat} (i : Atom r p q w v) (s : 0≤e) : Split r p q w e (e*v)
  | reverse {v e : Rat} (i : Atom r w q p v) (s : 0≤e) : Split r p q w e (e*v)
  | combine {v e d h : Rat} (i : Split r p q w e v) (j : Split r p q w h d) :
      Split r p q w (e+h) (v+d)

theorem interval (s : Jump r L x y z R p q w) (hr : 100000≤r)
    (k : Split r p q w a b) : b≤a*target r p q w := by
  induction k with
  | one t u => exact Rat.mul_le_mul_of_nonneg_left (valid s hr t) u
  | reverse t u =>
    rw [show target r p q w=target r w q p by unfold target cost;grind]
    exact Rat.mul_le_mul_of_nonneg_left (valid (undo s) hr t) u
  | combine _ _ i j => grind

def divided (r : Int) (P : Price) :=
  ∀ {L x y z R p q w : Int}, Jump r L x y z R p q w → Split r p q w 1 (P R z-P x L)

end E612.Nine
