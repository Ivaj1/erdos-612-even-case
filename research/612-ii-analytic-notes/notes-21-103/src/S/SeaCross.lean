import SeaStage
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d e h k m n s t u v X Y Z U V I J M N : Int}
variable {f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}

def slice (d e : Int) := (d:Rat)/((d:Rat)+e)
def bill (d e m : Int) : Rat :=
  if m<0 then 2*(-(m:Rat))*slice d e else -(m:Rat)

theorem sliceData (dd : 0≤d) (ee : 0≤e) (f : 0<d+e) :
    0≤slice d e ∧ slice d e≤1 ∧ ((d:Rat)+e)*slice d e=d := by
  have :=Rat.intCast_le_intCast.mpr dd
  have :=Rat.intCast_le_intCast.mpr ee
  have :=Rat.intCast_lt_intCast.mpr f
  apply portion <;> grind

theorem billSum (dd : 0≤d) (ee : 0≤e) (f : 0<d+e) (m : Int) :
    bill d e m+bill e d m= -2*(m:Rat) := by
  unfold bill
  split
  · have :=Rat.intCast_lt_intCast.mpr f
    have a:=sliceData dd ee f;have b:=sliceData ee dd (by omega)
    have h : slice d e+slice e d=1 := by
      have j : ((d:Rat)+e)*(slice d e+slice e d-1)=0 := by grind
      have g : 0<(d:Rat)+e := by grind
      have :=Rat.le_of_mul_le_mul_left (show ((d:Rat)+e)*(slice d e+slice e d)≤((d:Rat)+e)*1 by grind) g
      have :=Rat.le_of_mul_le_mul_left (show ((d:Rat)+e)*1≤((d:Rat)+e)*(slice d e+slice e d) by grind) g
      grind
    have :=congrArg (fun t => (m:Rat)*t) h
    grind
  grind

theorem billBound (dd : 0≤d) (ee : 0≤e) (f : 0<d+e)
    (a : -2*m≤d+e) : bill d e m≤(d:Rat) := by
  unfold bill
  split
  · have b:=sliceData dd ee f
    have :=Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr a) b.1
    grind
  have :=Rat.intCast_le_intCast.mpr (by omega : -m≤d);grind

theorem cut (s : Step r L x y z R p q w) (g : p+q+w≤26) (dx : L≤x) (dz : R≤z) :
    ∃ ξ, Flow (level r) (reduc x) (reduc L) ξ ξ
      ((27-(p:Rat)-q-w)*slice (x-L) (z-R)) := by
  have t:=lowTotal s (by omega)
  have f : Kind p q w:=⟨s.hp,s.hw,by omega,g⟩
  have :=s.left;have :=s.right;have :=f.facts
  let τ:=slice (x-L) (z-R)
  obtain ⟨i,j,h⟩:=sliceData (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
  let ξ:=reduc x-((q:Rat)-w)*τ
  have a : (((x-L:Int):Rat)+(z-R))=((q:Rat)-w)+((q:Rat)-p) := by
    have :=congrArg (fun z : Int => (z:Rat)) (by omega : x-L+(z-R)=q-w+(q-p))
    grind
  have b : ξ=reduc L+((q:Rat)-p)*τ := by
    have :=congrArg (fun u => u*τ) a
    unfold ξ reduc τ at *;grind
  exact ⟨ξ,.take (subArc s f i j rfl b (by grind))⟩
end E612.Sea
