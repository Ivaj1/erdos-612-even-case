import ChordTest
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}
variable {e : Args} {K : Int} {L U : Aff}

structure Part where
  p : Aff
  q : Aff
  w : Aff
  n : Expr
def Part.a (u : Part) := u.q-u.w
def Part.jump (u : Part) := u.q-u.p
def Part.dx (u : Part) := times u.a u.n
def Part.db (u : Part) := times u.jump u.n
def Part.cost (u : Part) (t : Aff) := times (t+t+t-u.p-u.q-u.w) u.n
def D : List Part → Expr
 | [] => lit 0
 | u::us => u.dx+u.db+D us
def G (t : Aff) : List Part → Expr
 | [] => lit 0
 | u::us => u.cost t+G t us
def row (t : Aff) (u : Part) (x b : Expr) :=
  [cast u.p-lit 1,cast u.q-lit 1,cast u.w-lit 1,u.n-lit 1]++
  enough t u.p u.q u.w x b++
  enough t u.p u.q u.w (x-times u.a (u.n-lit 1)) (b+times u.jump (u.n-lit 1))
def run (t : Aff) : List Part → Expr → Expr → List Expr
 | [],_,_ => []
 | u::us,x,b => row t u x b++run t us (x-u.dx) (b+u.db)

theorem partPay {u : Part} {t : Aff} {X B : Expr}
    (a : Valid e (row t u X B)) :
    Walk e.r (atS e.s t) (atE e X) (atE e B) (atE e (X-u.dx)) (atE e (B+u.db))
      (-atE e (u.cost t)) := by
  simp only [row,cat] at a
  obtain ⟨⟨i,v⟩,w⟩ := a
  simp only [cons,empty,and_true,eSub,eLit,eCast] at i
  have h := sound v;have j := sound w
  simp only [eSub,eAdd,eTimes,eLit,Part.a,Part.jump,affSub] at j
  rw [show -atE e (u.cost t)=atE e u.n*(atS e.s u.p+atS e.s u.q+atS e.s u.w-3*atS e.s t) by
    simp only [Part.cost,eTimes,affAdd,affSub];grind]
  apply Lane.series (n:=atE e u.n) (p:=atS e.s u.p) (q:=atS e.s u.q) (w:=atS e.s u.w)
    (by omega) (by omega) (by omega) (by omega) (by
      simp only [Part.dx,Part.a,eSub,eTimes,affSub];grind) (by
      simp only [Part.db,Part.jump,eAdd,eTimes,affSub];grind)
  intro i lo hi
  have j1 := along h (n:=atE e u.n-1)
    (by rw [Int.mul_comm (atE e u.n-1),Int.mul_comm (atE e u.n-1)];exact j) lo (by omega)
  exact j1

theorem travel {t : Aff} {X B : Expr} {us : List Part} (v : us≠[]) (a : Valid e (run t us X B)) :
    ∃ x b, Walk e.r (atS e.s t) (atE e X) (atE e B) x b (-atE e (G t us)) ∧
       x-b=atE e X-atE e B-atE e (D us) := by
  induction us generalizing X B with
  | nil => contradiction
  | cons u us ih =>
    rw [run,cat] at a
    have f := partPay a.1
    rw [D,G,eAdd,eAdd,eAdd]
    by_cases l : us=[]
    · subst us
      rw [D,G,eLit,Int.add_zero,Int.add_zero]
      refine ⟨_,_,f,?_⟩
      rw [eSub,eAdd];omega
    obtain ⟨x,b,h,e⟩ := ih l a.2
    refine ⟨x,b,?_,?_⟩
    · rw [Int.neg_add];exact f.join h
    rw [eSub,eAdd] at e;omega
end E612.Chords
