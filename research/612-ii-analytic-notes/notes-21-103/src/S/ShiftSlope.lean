import ShiftPlace
namespace E612.Shift
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

structure Rates (c d : Rat) : Prop where
  cl : -1/2≤c
  ch : 15*c≤2
  dl : 0≤d
  dh : 10*d≤7
  tilt : c≤2*d
  first : 13*c-d≤1

def cost (p q w : Int) : Rat := ((p+q+w-27:Int):Rat)
def rate (p q w : Int) (c d : Rat) := c*((q:Rat)-w)-d*((q:Rat)-p)
private theorem nn (u : 0≤a) (v : 0≤b) : 0≤a*b := Rat.mul_nonneg u v

theorem unsorted (hp : 1≤p) (e : m=p+q+w-27) (h : Rates c d) (j : c+d≤0) :
    rate p q w c d≤(2*(q:Rat)-26-m)*c-((q:Rat)-1)*d := by
  have := congrArg (fun z : Int => (z:Rat)) e
  have := nn (show 0≤-c-d by grind) (show 0≤(p:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hp;grind)
  have := congrArg (fun z : Int => c*(z:Rat)) e
  unfold rate
  grind

theorem sorted (hw : 1≤w) (e : m=p+q+w-27) (h : Rates c d) (j : 0≤c+d) :
    rate p q w c d≤((q:Rat)-1)*c+(26+(m:Rat)-2*q)*d := by
  have := nn j (show 0≤(w:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hw;grind)
  have := congrArg (fun z : Int => d*(z:Rat)) e
  unfold rate
  grind

theorem allHigh (hp : 1≤p) (hw : 1≤w) (hq : 14≤q) (hm : 28≤p+q+w)
    (h : Rates c d) : rate p q w c d ≤ cost p q w := by
  have Q : 0≤(q:Rat)-14 := by have := Rat.intCast_le_intCast.mpr hq;grind
  have M : 0≤cost p q w-1 := by have := Rat.intCast_le_intCast.mpr hm;unfold cost;grind
  by_cases j : 0≤c+d
  · have h1 := sorted (p:=p) (q:=q) (w:=w) hw rfl h j
    have := nn Q (show 0≤2*d-c by have := h.tilt;grind)
    have := nn M (show 0≤1-d by have := h.dh;grind)
    have := h.first
    unfold cost at *
    grind
  have h1:=unsorted (p:=p) (q:=q) (w:=w) hp rfl h (by grind)
  have := h.dl
  have := nn (show 0≤2*((q:Rat)-14)+1 by grind) (show 0≤-c by grind)
  have := nn (show 0≤(q:Rat)-1 by grind) h.dl
  have := nn M (show 0≤1+c by have:=h.cl;grind)
  unfold cost at *
  grind

theorem allFar (hp : 1≤p) (hw : 1≤w) (hq : 7≤q) (q1 : q≤13) (hm : 65≤p+q+w)
    (h : Rates c d) : rate p q w c d ≤ cost p q w := by
  have Q : 7≤(q:Rat) := by have := Rat.intCast_le_intCast.mpr hq;grind
  have Q1 : (q:Rat)≤13 := by have := Rat.intCast_le_intCast.mpr q1;grind
  have M : 38≤cost p q w := by have := Rat.intCast_le_intCast.mpr hm;unfold cost;grind
  by_cases j : 0≤c+d
  · have h1 := sorted (p:=p) (q:=q) (w:=w) hw rfl h j
    have := nn (show 0≤(q:Rat)-1 by grind) (show 0≤2-15*c by have:=h.ch;grind)
    have := nn (show 0≤26+cost p q w-2*q by grind) (show 0≤7-10*d by have:=h.dh;grind)
    unfold cost at *
    grind
  have h1:=unsorted (p:=p) (q:=q) (w:=w) hp rfl h (by grind)
  have := nn (show 0≤26+cost p q w-2*q by grind) (show 0≤1+2*c by have:=h.cl;grind)
  have := nn (show 0≤(q:Rat)-1 by grind) h.dl
  unfold cost at *
  grind

theorem cheapWing (s : Jump r L x y z R p q w)
    (hd : 0≤d) (d0 : d≤1/2) (hm : 28≤p+q+w) :
    rate p q w (-1/4) d ≤ cost p q w := by
  have h : Rates (-1/4) d := by constructor <;> grind
  by_cases t : 14≤q
  · exact allHigh s.hp s.hw t hm h
  have hq:=below s
  unfold low at hq
  have se : 28=p+q+w → 12≤q := by
    intro h
    have l:=enough s.toWindow (by omega)
    unfold legal at l;omega
  have : 0≤3*(p+q+w-27)+2*q-26 := by omega
  have z : 0≤2*(p+q+w-27)+5*q-53 := by omega
  have v:= Rat.intCast_nonneg.mpr this
  have u:= Rat.intCast_nonneg.mpr z
  have := Rat.intCast_le_intCast.mpr (show 28≤p+q+w by omega)
  have := Rat.intCast_le_intCast.mpr (show 7≤q by omega)
  have := Rat.intCast_le_intCast.mpr (show q≤13 by omega)
  by_cases j : 0≤-1/4+d
  · have:= sorted (p:=p) (q:=q) (w:=w) s.hw rfl h j
    have:=nn (show 0≤26+cost p q w-2*q by unfold cost;grind) (show 0≤1-2*d by grind)
    unfold cost at *
    grind
  have:=unsorted (p:=p) (q:=q) (w:=w) s.hp rfl h (by grind)
  have:=nn (show 0≤(q:Rat)-1 by grind) hd
  unfold cost at *
  grind

end E612.Shift
