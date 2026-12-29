import ChordLink
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

def independent (a : Expr) : Expr := ⟨a.lo,[]⟩
def count (i : Nat) : Expr := independent (if i=0 then cut 0 else cut i-cut (i-1))
structure Block where
  p : Aff
  q : Aff
  w : Aff
  i : Nat
def make (a : Block) : Part := ⟨a.p,a.q,a.w,count a.i⟩
def lead (P : Aff) : Part := ⟨P-con 1,P,con 1,count 0-H-cast ⟨0,if P.b=0 then 0 else 8⟩⟩
theorem same (n : Nat) (a : Int) :
    atE ⟨r,s,h,c⟩ (count n)=atE ⟨r,s,a,c⟩ (count n) := by simp [count,independent,atE,ev]
theorem stable (us : List Block) :
    atE ⟨r,s,h,c⟩ (D (us.map make))=atE ⟨r,s,0,c⟩ (D (us.map make)) := by
  induction us with
  | nil => simp [D,eLit]
  | cons x us ih =>
    rw [List.map_cons,D,eAdd,eAdd,eAdd,eAdd,ih]
    simp only [Part.dx,Part.db,make,eTimes]
    rw [same x.i 0 (h:=h)]
theorem falling (P : Aff) (us : List Block) :
    atE ⟨r,s,h,c⟩ (D (lead P::us.map make))=
      atE ⟨r,s,0,c⟩ (D (lead P::us.map make))-atS s P*h := by
  rw [D,eAdd,eAdd,eAdd,eAdd,stable us (h:=h)]
  simp only [Part.dx,Part.db,Part.a,Part.jump,lead,eTimes,eSub,eH,eCast,affSub,affConst]
  rw [same 0 0 (h:=h)]
  grind
end E612.Chords
