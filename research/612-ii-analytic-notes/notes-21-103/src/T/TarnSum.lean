import TarnArea
namespace E612.Tarn
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Headland

def total (f : Tile → Int) : List Tile → Int
  | [] => 0
  | t::ts => f t+total f ts

def active (u v n j : Int) := total (fun t=>t.rate u v n j)
def spend (u v n j : Int) := total (fun t=>t.charge u v n j)

def accumulate (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => accumulate f n + f n
def primitive (f : Int → Int) (x : Int) := accumulate f x.toNat

theorem exactDiff (f : Int → Int) (u : 0≤x) : diff (primitive f) x=f x := by
  unfold diff primitive
  rw [show (x+1).toNat=x.toNat+1 by omega,accumulate,show (x.toNat:Int)=x by omega]
  omega

variable {ts : List Tile}
def OK (ts : List Tile) := ∀ t∈ts, 0≤t.amt

theorem listStep (h : OK ts) (f : 0<n) :
    10*n*active u v n j ts ≤ spend u v n (j+1) ts-spend u v n j ts := by
  unfold active spend
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have :=ih (fun t a=>h _ (List.mem_cons_of_mem _ a))
    have :=tileStep (u:=u) (v:=v) (j:=j) t (h _ (by simp)) f
    simp only [total,Int.mul_add];omega

theorem listPay (h : OK ts) (f : Mix r b A B u v n) :
    100*(spend u v n x ts-spend u v n 0 ts)≤total Tile.a0 ts*u+total Tile.a1 ts*v := by
  unfold spend
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    have :=ih (fun t a=>h _ (List.mem_cons_of_mem _ a))
    have :=tilePay (x:=x) t (h _ (by simp)) f
    simp only [total,Int.add_mul];omega

structure Cover where
  base : Int
  tiles : List Tile
deriving Repr, DecidableEq

def Cover.slope (C : Cover) (u v n j : Int) := C.base+active u v n j C.tiles
def Cover.endCost (C : Cover) (c A : Int) (f : Tile → Int) :=
  250000000*(4*c-A)+8500000*C.base+total f C.tiles

def Paid (C : Cover) (c A B θ : Int) := OK C.tiles ∧
  C.endCost c A Tile.a0≤1000*cap θ ∧ C.endCost c B Tile.a1≤1000*cap θ

theorem length (C : Cover) (h : Paid C c A B θ) (m : Mix r b A B u v n) :
    let W:=primitive (C.slope u v n)
    1000000*(c*r-b)+W (8500*r)-W 0 ≤ cap θ*r := by
  let W:=primitive (C.slope u v n)
  have z:=m.size
  have t:=Cliff.cumulative (fun j=>10*n*(W j-C.base*j)-spend u v n j C.tiles)
    (s:=1) (t:=0) (show (0:Int)≤8500*r by omega) (by
      intro i l v0
      have g:=listStep (u:=u) (v:=v) (j:=i) h.1 m.den
      have e : W (i+1)-W i=C.base+active u v n i C.tiles:=exactDiff (C.slope u v n) l
      rw [show W (i+1)=W i+(C.base+active u v n i C.tiles) by omega]
      grind)
  have j:=listPay (x:=8500*r) h.1 m
  have a:=Int.mul_le_mul_of_nonneg_right h.2.1 m.first
  have y:=Int.mul_le_mul_of_nonneg_right h.2.2 m.last
  unfold Cover.endCost at a y
  have E:=m.eq;have L:=m.atMost
  have v0:=congrArg (fun z=>(1000000000*c+8500000*C.base-1000*cap θ)*z) E
  change 1000000*(c*r-b)+W (8500*r)-W 0 ≤ cap θ*r
  by_cases k : 1000000*(c*r-b)+W (8500*r)-W 0 ≤ cap θ*r
  · exact k
  have :=Int.mul_pos m.den (show 0<1000000*(c*r-b)+W (8500*r)-W 0-cap θ*r by omega)
  grind
end E612.Tarn
