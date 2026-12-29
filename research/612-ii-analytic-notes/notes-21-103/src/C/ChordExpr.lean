import ChordPower
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}

structure Expr where
  lo : Poly
  shift : Poly
instance : Add Expr := ⟨fun a b=>⟨plus a.lo b.lo,plus a.shift b.shift⟩⟩
instance : Sub Expr := ⟨fun a b=>⟨plus a.lo (stretch (-1) b.lo),plus a.shift (stretch (-1) b.shift)⟩⟩
def times (m : Aff) (a : Expr) : Expr := ⟨sc m a.lo,sc m a.shift⟩
def cast (v : Aff) : Expr := ⟨[constF v.a,constF v.b],[]⟩
def H : Expr := ⟨[],[constF 1]⟩
def R : Expr := ⟨[rankF],[]⟩
def cut (i : Nat) : Expr := ⟨[basis i],[]⟩
def lit (i : Int) : Expr := ⟨[constF i],[]⟩
def substitute (a : Expr) (v : Aff) := plus a.lo (sc v a.shift)

structure Args where
  r : Int
  s : Int
  h : Int
  c : List Int
def atE (e : Args) (a : Expr) :=
  ev e.r e.s e.c a.lo+e.h*ev e.r e.s e.c a.shift
variable {e : Args} {a b : Expr} {v : Aff}

theorem eAdd (a b : Expr) : atE e (a+b)=atE e a+atE e b := by
  change ev _ _ _ (plus a.lo b.lo)+e.h*ev _ _ _ (plus a.shift b.shift)=_
  simp only [evAdd,atE];grind
theorem eSub (a b : Expr) : atE e (a-b)=atE e a-atE e b := by
  change ev _ _ _ (plus a.lo (stretch (-1) b.lo))+e.h*ev _ _ _ (plus a.shift (stretch (-1) b.shift))=_
  simp only [evAdd,evScale,atE];grind
theorem eTimes (v : Aff) (a : Expr) : atE e (times v a)=atS e.s v*atE e a := by
  simp only [times,atE,evSc];grind
theorem eCast (v : Aff) : atE e (cast v)=atS e.s v := by simp [atE,cast,ev,constVal,atS]
theorem eLit (u : Int) : atE e (lit u)=u := by simp [atE,lit,ev,constVal]
theorem eH : atE e H=e.h := by simp [atE,H,ev,constVal]
theorem eR : atE e R=e.r := by simp [atE,R,ev,val,rankF,dot]
theorem eSubst (a : Expr) (v : Aff) :
    ev r s c (substitute a v)=ev r s c a.lo+atS s v*ev r s c a.shift := by
  simp only [substitute,evAdd,evSc]

def good (l : List Int) (K : Int) (u v : Aff) (a : Expr) :=
  safe l K (substitute a u) && safe l K (substitute a v)

structure Region (e : Args) (l : List Int) (K : Int) (u v : Aff) : Prop where
  rank : 500≤e.r
  nonneg : 0≤e.s
  upper : e.s≤K
  pos : 0<K
  low : atS e.s u≤e.h
  high : e.h≤atS e.s v
  near : e.c=rounds e.r l

theorem positive {K : Int} {u v : Aff} (z : Region e l K u v) (w : good l K u v a=true) :
    0≤atE e a := by
  obtain ⟨r0,s0,h,k,lo,hi,c0⟩ := z
  simp only [good,Bool.and_eq_true] at w
  have x:=evSafe r0 s0 h k w.1
  have y:=evSafe r0 s0 h k w.2
  rw [←c0,eSubst] at x y
  unfold atE
  by_cases u0 : 0≤ev e.r e.s e.c a.shift
  · have := Int.mul_le_mul_of_nonneg_right lo u0;omega
  have := Int.mul_le_mul_of_nonpos_right hi (show ev e.r e.s e.c a.shift≤0 by omega)
  omega
end E612.Chords
