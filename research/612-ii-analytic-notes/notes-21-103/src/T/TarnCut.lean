import TarnWeights
namespace E612.Tarn
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Headland

structure Wall where
  dx : Int
  dy : Int
  ca : Int
  cb : Int
deriving Repr, DecidableEq

def Wall.valid (t : Wall) (u v n k j y : Int) :=
  t.dx*(10*n*j*k)+t.dy*(10*n*y) ≤ (t.ca*u+t.cb*v)*k

structure Edge where
  dx : Int
  ca : Int
  cb : Int
deriving Repr, DecidableEq

def Edge.valid (t : Edge) (u v n j : Int) :=
  t.dx*(10*n*j)≤t.ca*u+t.cb*v

def cut (t s : Wall) : Edge :=
  ⟨s.dx*t.dy-t.dx*s.dy,s.ca*t.dy-t.ca*s.dy,s.cb*t.dy-t.cb*s.dy⟩

theorem eliminate {t s : Wall} (a : t.valid u v n k j y) (b : s.valid u v n k j y)
    (i : 0<t.dy) (g : s.dy<0) (p : 0<k) : (cut t s).valid u v n j := by
  have :=Int.mul_le_mul_of_nonneg_left a (show 0≤-s.dy by omega)
  have :=Int.mul_le_mul_of_nonneg_left b (show 0≤t.dy by omega)
  simp only [Edge.valid,cut]
  apply Classical.byContradiction; intro zz
  have :=Int.mul_pos p (show 0<(s.dx*t.dy-t.dx*s.dy)*(10*n*j)-
     ((s.ca*t.dy-t.ca*s.dy)*u+(s.cb*t.dy-t.cb*s.dy)*v) by omega)
  grind

theorem vertical {t : Wall} (a : t.valid u v n k j y) (e : t.dy=0) (p : 0<k) :
    Edge.valid ⟨t.dx,t.ca,t.cb⟩ u v n j := by
  unfold Wall.valid at a;rw [e] at a
  change t.dx*(10*n*j)≤t.ca*u+t.cb*v
  apply Classical.byContradiction; intro zz
  have :=Int.mul_pos p (show 0<t.dx*(10*n*j)-(t.ca*u+t.cb*v) by omega)
  grind

structure Slice where
  span : Box
  low : Int
  high : Int
deriving Repr, DecidableEq

def Slice.ok (s : Slice) (u v n j : Int) :=
  s.span.covers u v n j ∧ s.low*(u+v)≤10*n*j ∧ 10*n*j≤s.high*(u+v)

def beginSlice : Slice := ⟨⟨0,85000,0,85000⟩,0,85000⟩

def Slice.liftLo (s : Slice) (x y : Int) : Slice :=
  let t:=s.span
  let c:=if x+y>t.l+t.L || (x+y==t.l+t.L && x>t.l) then {t with l:=x,L:=y} else t
  ⟨c,max s.low (min x y),s.high⟩
def Slice.liftHi (s : Slice) (x y : Int) : Slice :=
  let t:=s.span
  let c:=if x+y<t.h+t.H || (x+y==t.h+t.H && x<t.h) then {t with h:=x,H:=y} else t
  ⟨c,s.low,min s.high (max x y)⟩

theorem widenLo {t : Slice} (c : t.ok u v n j) (e : x*u+y*v≤10*n*j)
    (a : 0≤u) (b : 0≤v) : (t.liftLo x y).ok u v n j := by
  have :=Int.mul_le_mul_of_nonneg_right (show min x y≤x by omega) a
  have :=Int.mul_le_mul_of_nonneg_right (show min x y≤y by omega) b
  have f : min x y*(u+v)≤10*n*j :=by rw [Int.mul_add];omega
  have g : max t.low (min x y)*(u+v)≤10*n*j := by
    have :=c.2.1
    rcases (show max t.low (min x y)=t.low ∨ max t.low (min x y)=min x y by omega) with z|z <;>rw [z] <;>assumption
  simp only [Slice.liftLo];split
  all_goals
    simp only [Slice.ok,Box.covers,Box.left,Box.right] at c ⊢
    omega

theorem widenHi {t : Slice} (c : t.ok u v n j) (e : 10*n*j≤x*u+y*v)
    (a : 0≤u) (b : 0≤v) : (t.liftHi x y).ok u v n j := by
  have :=Int.mul_le_mul_of_nonneg_right (show x≤max x y by omega) a
  have :=Int.mul_le_mul_of_nonneg_right (show y≤max x y by omega) b
  have f : 10*n*j≤max x y*(u+v) :=by rw [Int.mul_add];omega
  have g : 10*n*j≤min t.high (max x y)*(u+v) := by
    have :=c.2.2
    rcases (show min t.high (max x y)=t.high ∨ min t.high (max x y)=max x y by omega) with z|z <;>rw [z] <;>assumption
  simp only [Slice.liftHi];split
  all_goals
    simp only [Slice.ok,Box.covers,Box.left,Box.right] at c ⊢
    omega

def Slice.add (s : Slice) (t : Edge) :=
  if t.dx>0 then s.liftHi (-(-t.ca/t.dx)) (-(-t.cb/t.dx))
  else if t.dx<0 then s.liftLo ((-t.ca)/(-t.dx)) ((-t.cb)/(-t.dx))
  else if max t.ca t.cb<0 then {s with low:=1,high:=0}
  else s

theorem divLower (x : Int) (a : 0<d) : d*(x/d)≤x :=by
  have :=Int.emod_nonneg x (show d≠0 by omega)
  have :=Int.emod_add_mul_ediv x d
  omega
end E612.Tarn
