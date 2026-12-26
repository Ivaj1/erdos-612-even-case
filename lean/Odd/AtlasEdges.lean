import Odd.AtlasCode
namespace E612.Odd.Cross.Strip.Mesh
abbrev Edge := ℕ × ℕ
def A (n : ℕ) := n%(base^3)
def B (n : ℕ) := n/(base^3)%(base^3)
def C (n : ℕ) := n/(base^6)%(base^3)
def edges (n : ℕ) : List Edge := [(A n,B n),(B n,C n),(C n,A n)]
def beforeEdge (i j : Edge) : Bool :=
  if i.1 == j.1 then decide (i.2≤j.2) else decide (i.1≤j.1)

def weave : ℕ → List Edge → List Edge → List Edge
  | 0,xs,ys => xs++ys
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | d+1,x::xs,y::ys => if beforeEdge x y then x :: weave d xs (y::ys)
    else y :: weave d (x::xs) ys

def ordering : ℕ → ℕ → List Edge → List Edge
  | 0,_,xs => xs
  | d+1,n,xs =>
    if n≤1 then xs else
    weave n (ordering d (n/2) (xs.take (n/2))) (ordering d (n-n/2) (xs.drop (n/2)))

theorem weave_perm (d : ℕ) (xs ys : List Edge) : (weave d xs ys).Perm (xs++ys) := by
  induction d generalizing xs ys with
  | zero => simp [weave]
  | succ d ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split
        · exact (ih _ _).cons _
        · exact ((ih _ _).cons y).trans List.perm_middle.symm

theorem ordering_perm (d n : ℕ) (xs : List Edge) : (ordering d n xs).Perm xs := by
  induction d generalizing n xs with
  | zero => simp [ordering]
  | succ d ih =>
    rw [ordering]
    split
    · exact .refl _
    · refine (weave_perm _ _ _).trans (((ih _ _).append (ih _ _)).trans ?_)
      rw [List.take_append_drop]

def closed (ns : List ℕ) (bd : List Edge) : Bool :=
  let es := ns.flatMap edges ++ bd.map Prod.swap
  ordering 14 es.length es == ordering 14 es.length (es.map Prod.swap)

def rim (s : Params) (v : Point) : Bool :=
  v.h==unit && decide (v.z≤v.x) && decide (v.x+v.z≤80*unit) &&
  if s.t==8 then decide (23*unit≤2*(v.x+v.z)) else decide (66*unit≤5*(v.x+v.z))

def pad (s : Params) (n : ℕ) : Bool :=
  let a := unpack (A n)
  let b := unpack (B n)
  let c := unpack (C n)
  rim s a && rim s b && rim s c && decide (0<(tri a b c).d)

def wall (e : Edge) : Bool :=
  let a := unpack e.1
  let b := unpack e.2
  (a.z==0 && b.z==0 && decide (a.x<b.x)) ||
  (a.x==a.z && b.x==b.z && decide (b.x<a.x))

def top (e : Edge) : Bool :=
  let a := unpack e.1
  let b := unpack e.2
  a.x==80*unit && a.z==0 && b.x==40*unit && b.z==40*unit

structure Patch where
  extra : List ℕ
  roof : Edge
  sides : List Edge

def audit (s : Params) (ns : List ℕ) (p : Patch) : Bool :=
  top p.roof && p.sides.all wall && p.extra.all (pad s) &&
    closed (ns++p.extra) (p.roof::p.sides)
end E612.Odd.Cross.Strip.Mesh
