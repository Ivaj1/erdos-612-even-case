import OctetPlace
namespace E612.Octet
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def correction (r : Int) (A B : Rat) :=
  min (((r:Rat)+3/2)*(A-B)/3) ((r:Rat)/16*max 0 (12*(r:Rat)-26-((r:Rat)+3/2)*(A+B)))

def value (r : Int) (A B Z : Rat) :=
  max (correction r A B) (((r:Rat)+3/2)*(A-B)/3 + ((r:Rat)-1/3)*((r:Rat)+3/2)*Z)

theorem space (s : Step r L x y z R p q w) (v : Position r x L p q w k A B) :
    0≤A ∧ 0≤B ∧ A+B≤12 := by
  rcases v with ⟨a,b,c,d⟩
  have h1 := s.start;have h2 := s.finish
  unfold lit at h1 h2
  have i := Rat.intCast_le_intCast.mpr (show x+L≤12*r by omega)
  have j := Rat.intCast_le_intCast.mpr (show R+z≤12*r by omega)
  have x1 := congrArg (fun t : Int => (t:Rat)) s.left
  have x2 := congrArg (fun t : Int => (t:Rat)) s.right
  have n : 0<(r:Rat)+3/2 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have e := nn (show 0≤1-k by grind) (Rat.intCast_nonneg.mpr (show 0≤x-1 by have := s.hx;omega))
  have u := nn (show 0≤1-k by grind) (Rat.intCast_nonneg.mpr (show 0≤L-1 by have := s.hL;omega))
  have t := nn a (Rat.intCast_nonneg.mpr (show 0≤R-1 by have := s.hR;omega))
  have o := nn a (Rat.intCast_nonneg.mpr (show 0≤z-1 by have := s.hz;omega))
  have g := Rat.mul_le_mul_of_nonneg_left i (show 0≤1-k by grind)
  have l := Rat.mul_le_mul_of_nonneg_left j a
  have m1 := congrArg (fun h => k*h) x1
  have m2 := congrArg (fun h => k*h) x2
  refine ⟨?_,?_,?_⟩ <;> apply Rat.le_of_mul_le_mul_left _ n <;> grind

theorem nearPaid (s : Step r L x y z R p q w) (v : Position r x L p q w k A B)
    (h : 1≤p+q+w-24) (g : tilts A B a d) :
    a*((q:Rat)-w)-d*((q:Rat)-p)≤((p:Rat)+q+w-24) := by
  obtain ⟨u,w0,t⟩ := space s v
  have z := short s
  have j := special z rfl h s.hp s.hw
  have f : Tiny p q w ∨ (q-w-(q-p)≤11*(p+q+w-24) ∧ q-w-4*(q-p)≤11*(p+q+w-24)) := by unfold Tiny;grind
  have := climb g u w0 t z rfl h s.hp s.hw (f.imp_left (room s v))
  grind


theorem whole (hr : 1000≤r) (n : 0≤B) (le : B≤A) (j : A+B≤11) :
    correction r A B=((r:Rat)+3/2)*(A-B)/3 := by
  have u := Rat.intCast_le_intCast.mpr hr
  have s := nn (show 0≤(r:Rat)+3/2 by grind) (show 0≤11-(A+B) by grind)
  have k := nn (show 0≤(r:Rat)+3/2 by grind) (show 0≤12-(A-B) by grind)
  have b : 12*(r:Rat)-26-((r:Rat)+3/2)*(A+B)≥80 := by grind
  have := Rat.mul_le_mul_of_nonneg_left b (show 0≤(r:Rat)/16 by grind)
  unfold correction
  simp only [Rat.max_def,Rat.min_def]
  grind

theorem size (hr : (1000:Rat)≤a) (n : d≤4*a)
    (b0 : 0≤b) (h : v≤(b+44)/11-(a+3/2)/125) :
    d+(a-1/3)*v≤a*b/11 := by
  have := Rat.mul_le_mul_of_nonneg_left h (show 0≤a-1/3 by grind)
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤a-1000 by grind)
  grind

theorem account (hr : 1000≤r) (n : 0≤B) (le : B≤A) (hi : ((r:Rat)+3/2)*(A+B)≤12*r)
    (h : v≤guard A B-1/125) :
    0≤value r A B v ∧ value r A B v≤(r:Rat)/11*max 0 (12*(r:Rat)-26-((r:Rat)+3/2)*(A+B)) := by
  have u := Rat.intCast_le_intCast.mpr hr
  have f := outer (show 0≤A by grind) n (by
    have := Rat.mul_nonneg (show 0≤(r:Rat) by grind) (show 0≤A+B by grind)
    by_cases t : A+B≤12
    · exact t
    have := nn (show 0≤(r:Rat)+3/2 by grind) (show 0≤A+B-12 by grind)
    grind)
  have k := nn (show 0≤(r:Rat)+3/2 by grind) (show 0≤A-B by grind)
  have j := nn (show 0≤(r:Rat)+3/2 by grind) (show 0≤B by grind)
  let b := max 0 (12*(r:Rat)-26-((r:Rat)+3/2)*(A+B))
  have b0 : 0≤b := by unfold b;simp only [Rat.max_def];grind
  have b1 : 12*(r:Rat)-26-((r:Rat)+3/2)*(A+B)≤b := by unfold b;simp only [Rat.max_def];grind
  have := nn (show 0≤(r:Rat) by grind) b0
  have t:=Rat.mul_le_mul_of_nonneg_left h (show 0≤(r:Rat)+3/2 by grind)
  have t':=Rat.mul_le_mul_of_nonneg_left f (show 0≤(r:Rat)+3/2 by grind)
  have := size (a:=r) (d:=((r:Rat)+3/2)*(A-B)/3) (v:=((r:Rat)+3/2)*v) (by grind) (by grind) b0 (by grind)
  unfold value correction
  unfold b at *
  simp only [Rat.min_def,Rat.max_def] at *
  grind
end E612.Octet
