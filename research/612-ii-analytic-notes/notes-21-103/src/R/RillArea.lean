import NessBase
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness

def raster (B : Int) : Int := if B≤-28 then 4000 else if B≤-4 then 3500 else 3000

structure Box where
  l : Int
  h : Int
  L : Int
  H : Int
deriving Repr, DecidableEq

structure Tile where
  src : Box
  amt : Int
deriving Repr, DecidableEq

structure Mix (r b A B u v n : Int) : Prop where
  size : 1000000000≤r
  first : 0≤u
  last : 0≤v
  den : 0<n
  eq : u+v=n*r
  atMost : A*u+B*v≤4*n*b

def Box.left (w : Box) (u v : Int) := w.l*u+w.L*v
def Box.right (w : Box) (u v : Int) := w.h*u+w.H*v
def Box.covers (w : Box) (u v n j : Int) := w.left u v≤10*n*j ∧ 10*n*j≤w.right u v
instance (w : Box) (u v n j : Int) : Decidable (w.covers u v n j) := by
  unfold Box.covers;infer_instance
def Tile.rate (t : Tile) (u v n j : Int) := if t.src.covers u v n j then t.amt else 0
def Tile.charge (t : Tile) (u v n j : Int) :=
  t.amt*max 0 (min (10*n*j) (t.src.right u v+10*n)-t.src.left u v)
def Tile.a0 (t : Tile) := t.amt*(100*max 0 (t.src.h-t.src.l)+1)
def Tile.a1 (t : Tile) := t.amt*(100*max 0 (t.src.H-t.src.L)+1)

theorem tileStep (t : Tile) (h : 0≤t.amt) (f : 0<n) :
    10*n*t.rate u v n j≤t.charge u v n (j+1)-t.charge u v n j := by
  have e : 10*n*(j+1)=10*n*j+10*n := by grind
  unfold Tile.rate Tile.charge;rw [e]
  split
  next c =>
    unfold Box.covers at c
    rw [Int.min_eq_left (by omega : 10*n*j+10*n≤t.src.right u v+10*n),
      Int.min_eq_left (by omega : 10*n*j≤t.src.right u v+10*n),
      Int.max_eq_right (by omega : 0≤10*n*j+10*n-t.src.left u v),
      Int.max_eq_right (by omega : 0≤10*n*j-t.src.left u v)]
    grind
  have i : max 0 (min (10*n*j) (t.src.right u v+10*n)-t.src.left u v) ≤
      max 0 (min (10*n*j+10*n) (t.src.right u v+10*n)-t.src.left u v) := by omega
  have :=Int.mul_le_mul_of_nonneg_left i h;omega

theorem tilePay (t : Tile) (h : 0≤t.amt) (f : Mix r b A B u v n) :
    100*(t.charge u v n x-t.charge u v n 0)≤t.a0*u+t.a1*v := by
  obtain ⟨hr,hu,hv,hn,eq,_⟩:=f
  have l : 1000*n≤u+v := by
    have :=Int.mul_le_mul_of_nonneg_left (show 1000≤r by omega) (show 0≤n by omega);grind
  have e:=Int.mul_le_mul_of_nonneg_right (show t.src.h-t.src.l≤max 0 (t.src.h-t.src.l) by omega) hu
  have i:=Int.mul_le_mul_of_nonneg_right (show t.src.H-t.src.L≤max 0 (t.src.H-t.src.L) by omega) hv
  have z:=Int.mul_nonneg (show 0≤max 0 (t.src.h-t.src.l) by omega) hu
  have y:=Int.mul_nonneg (show 0≤max 0 (t.src.H-t.src.L) by omega) hv
  have s : 100*max 0 (min (10*n*x) (t.src.right u v+10*n)-t.src.left u v)≤
      (100*max 0 (t.src.h-t.src.l)+1)*u+(100*max 0 (t.src.H-t.src.L)+1)*v := by
    by_cases q : min (10*n*x) (t.src.right u v+10*n)≤t.src.left u v
    · rw [Int.max_eq_left (by omega : min (10*n*x) (t.src.right u v+10*n)-t.src.left u v≤0)]
      grind
    rw [Int.max_eq_right (by omega : 0≤min (10*n*x) (t.src.right u v+10*n)-t.src.left u v)]
    have g : min (10*n*x) (t.src.right u v+10*n)≤t.src.right u v+10*n := by omega
    simp only [Box.right,Box.left] at *
    grind
  have :=Int.mul_le_mul_of_nonneg_left s h
  have z0 : 0≤t.charge u v n 0 := by unfold Tile.charge;exact Int.mul_nonneg h (by omega)
  simp only [Tile.charge,Tile.a0,Tile.a1] at *
  grind
end E612.Rill
