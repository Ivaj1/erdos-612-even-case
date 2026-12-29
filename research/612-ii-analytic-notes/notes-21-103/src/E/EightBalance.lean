import EightPlace
namespace E612.Eight
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

def correction (r : Int) (A B : Rat) :=
  min (((r:Rat)+4)*(A-B)/3) ((r:Rat)/16*max 0 (12*(r:Rat)-24-((r:Rat)+4)*(A+B)))

def value (r : Int) (A B Z : Rat) :=
  correction r A B + ((r:Rat)-1/3)*((r:Rat)+4)*Z

theorem space (s : Step r L x y z R p q w) (v : Position r x L p q w k A B) :
    0≤A ∧ 0≤B ∧ A+B≤12 := by
  rcases v with ⟨a,b,c,d⟩
  have h1 := s.start;have h2 := s.finish
  unfold lit at h1 h2
  have i := Rat.intCast_le_intCast.mpr (show x+L≤12*(r+4) by omega)
  have j := Rat.intCast_le_intCast.mpr (show R+z≤12*(r+4) by omega)
  have x1 := congrArg (fun t : Int => (t:Rat)) s.left
  have x2 := congrArg (fun t : Int => (t:Rat)) s.right
  have n : 0<(r:Rat)+4 := by have := Rat.intCast_le_intCast.mpr s.hr;grind
  have e := nn (show 0≤1-k by grind) (Rat.intCast_nonneg.mpr (show 0≤x by have := s.hx;omega))
  have u := nn (show 0≤1-k by grind) (Rat.intCast_nonneg.mpr (show 0≤L by have := s.hL;omega))
  have t := nn a (Rat.intCast_nonneg.mpr (show 0≤R by have := s.hR;omega))
  have o := nn a (Rat.intCast_nonneg.mpr (show 0≤z by have := s.hz;omega))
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

theorem whole (hr : 3000≤r) (n : 0≤B) (le : B≤A) (hi : A+B≤12)
    (j : A+B≤11 ∨ 1/200≤guard A B) :
    correction r A B=((r:Rat)+4)*(A-B)/3 := by
  have := outer (show 0≤A by grind) n hi
  have u := Rat.intCast_le_intCast.mpr hr
  have h : A+B≤12-11/200 := by grind
  have s := nn (show 0≤(r:Rat)+4 by grind) (show 0≤(12-11/200)-(A+B) by grind)
  have k := nn (show 0≤(r:Rat)+4 by grind) (show 0≤12-(A-B) by grind)
  have b : 12*(r:Rat)-24-((r:Rat)+4)*(A+B)≥80 := by grind
  have := Rat.mul_le_mul_of_nonneg_left b (show 0≤(r:Rat)/16 by grind)
  unfold correction
  simp only [Rat.max_def,Rat.min_def]
  grind

theorem account (hr : 3000≤r) (n : 0≤B) (le : B≤A) (hi : A+B≤12)
    (e : 0≤v) (h : v=0 ∨ v≤guard A B-1/200) :
    0≤value r A B v ∧ value r A B v≤(r:Rat)/11*max 0 (12*(r:Rat)-24-((r:Rat)+4)*(A+B)) := by
  have u := Rat.intCast_le_intCast.mpr hr
  have f := outer (show 0≤A by grind) n hi
  have k := Rat.mul_nonneg (show 0≤(r:Rat)+4 by grind) (show 0≤A-B by grind)
  have j := Rat.mul_nonneg (show 0≤(r:Rat)+4 by grind) (show 0≤12-A+B by grind)
  have x := nn (show 0≤(r:Rat) by grind) (show 0≤max 0 (12*(r:Rat)-24-((r:Rat)+4)*(A+B)) by
    simp only [Rat.max_def];grind)
  unfold value
  rcases h with h|h
  · unfold correction;subst v;simp only [Rat.min_def,Rat.max_def] at *;grind
  have b:=nn (show 0≤(r:Rat)+4 by grind) e
  have :=nn (show 0≤(r:Rat) by grind) b
  have :=nn (show 0≤(r:Rat)-1/3 by grind) b
  have t:=(Rat.mul_le_mul_of_nonneg_left (show v≤(12-A-B)/11-1/200 by grind)
    (show 0≤(r:Rat)+4 by grind))
  have := Rat.mul_le_mul_of_nonneg_left t (show 0≤(r:Rat) by grind)
  have := nn (show 0≤(r:Rat) by grind) (show 0≤(r:Rat)-3000 by grind)
  rw [whole hr n le hi (.inr (by grind))]
  have y := Rat.mul_le_mul_of_nonneg_left
    (show 12*(r:Rat)-24-((r:Rat)+4)*(A+B)≤max 0 (12*(r:Rat)-24-((r:Rat)+4)*(A+B)) by
        simp only [Rat.max_def];grind) (show 0≤(r:Rat) by grind)
  grind
end E612.Eight
