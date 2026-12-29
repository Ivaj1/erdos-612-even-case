import ChordArm
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

def A (t : Aff) (us : List Part) := degree t+lit 1-times (con 3) H-times (con 2) (D us)
def extra (t P : Aff) (us : List Part) : List Expr :=
  [A t us, times P (times (con 2) R-H)-(degree t+lit 1-D us-times (con 2) H),
    times P (times (con 2) R)-degree t+H-cast P,
    times (P-con 1) (cast t-lit 4+times (con 2) (G t us))-
      times (P+P+con 1-(t+t+t)) (A t us),R-H,H-lit 1]
def duties (t P : Aff) (us : List Part) :=
  extra t P us ++ run t us (D us+H) H

theorem finish {t P : Aff} {us : List Part}
    (hr : 500≤e.r) (ht : 1≤atS e.s t) (hp : 2≤atS e.s P)
    (ne : us≠[]) (bill : Valid e (duties t P us))
    (link : atE e (A t us)=(atS e.s P-1)*k) : Counter e.r (atS e.s t) := by
  rw [duties,cat] at bill
  obtain ⟨b,r⟩ := bill
  obtain ⟨x,y,v,u⟩ := travel ne r
  rw [eAdd,eH] at u v
  rw [show y=x by omega] at v
  simp only [extra,cons,empty,and_true,eSub,eAdd,eR,eH,eTimes,eLit,eCast,
    affSub,affAdd,affConst,atDegree] at b
  obtain ⟨a,c,w,l,g,h⟩ := b
  rw [link] at a l
  simp only [A,atDegree,eSub,eAdd,eH,eLit,eTimes,affConst] at link
  have pos : 0<atS e.s P-1 := by omega
  have sz := Int.mul_le_mul_of_nonneg_right ht (show 0≤3*e.r-1 by omega)
  rw [Int.one_mul] at sz
  have comm : atS e.s P*(2*e.r)=2*e.r*atS e.s P := Int.mul_comm _ _
  have s : Seat.Setup e.r (atS e.s t) (atS e.s P) e.h (atS e.s t*(3*e.r-1)+1-e.h) :=
    ⟨by omega,ht,hp,by omega,by omega,by omega,rfl,by omega,by omega⟩
  have nk : 0≤k := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];exact a) pos
  apply Lane.close s nk (D:=atE e (D us)) (by omega) _ _ v
  · rw [Int.mul_comm] at c;omega
  have q : (2*atS e.s P+1-3*atS e.s t)*k≤atS e.s t-4+2*atE e (G t us) := by
    apply Int.le_of_mul_le_mul_left _ pos
    grind
  omega
end E612.Chords
