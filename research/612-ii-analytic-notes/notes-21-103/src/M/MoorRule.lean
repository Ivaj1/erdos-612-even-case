import MoorBase
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

structure Piece where
  stop : Int
  head : Int
  tail : Int

def sum (v : Piece → Int) (x l : Int) : List Piece → Int
  | [] => 0
  | p::ps => v p*(min x p.stop-min x l)+sum v x p.stop ps

def full (v : Piece → Int) (l : Int) : List Piece → Int
  | [] => 0
  | p::ps => v p*(p.stop-l)+full v p.stop ps

def Works (r b l : Int) : List Piece → Prop
  | [] => l=8500*r
  | p::ps => l≤p.stop ∧ (∀ j, l≤j → j<p.stop → Standard r b j p.head p.tail) ∧
                  Works r b p.stop ps

variable {ps : List Piece}

theorem endBound (w : Works r b l ps) : l≤8500*r := by
  induction ps generalizing l with
  | nil => exact Int.le_of_eq w
  | cons p ps ih => exact Int.le_trans w.1 (ih w.2.2)

theorem atLeft (w : Works r b l ps) (d : x≤l) (v : Piece → Int) :
    sum v x l ps=0 := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    rw [sum,ih w.2.2 (Int.le_trans d w.1),Int.min_eq_left d,Int.min_eq_left (Int.le_trans d w.1)]
    simp

theorem atRight (w : Works r b l ps) (d : 8500*r≤x) (v : Piece → Int) :
    sum v x l ps=full v l ps := by
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have i:=Int.le_trans (endBound w.2.2) d
    rw [sum,full,ih w.2.2,Int.min_eq_right i,Int.min_eq_right (Int.le_trans w.1 i)]

theorem rate (w : Works r b l ps) (d : l≤x) (e : x<8500*r) :
    Standard r b x (sum Piece.head (x+1) l ps-sum Piece.head x l ps)
       (sum Piece.tail (x+1) l ps-sum Piece.tail x l ps) := by
  induction ps generalizing l with
  | nil => simp only [Works] at w;omega
  | cons p ps ih =>
    by_cases c : x<p.stop
    · have h (v : Piece → Int) : sum v (x+1) l (p::ps)-sum v x l (p::ps)=v p := by
        rw [sum,sum,atLeft w.2.2 (by omega : x+1≤p.stop),atLeft w.2.2 (by omega : x≤p.stop),
          Int.min_eq_left (by omega : x+1≤p.stop),Int.min_eq_left (by omega : x≤p.stop),
          Int.min_eq_right (by omega : l≤x+1),Int.min_eq_right d]
        grind
      rw [h,h];exact w.2.1 x d c
    have h (v : Piece → Int) : sum v (x+1) l (p::ps)-sum v x l (p::ps)=
        sum v (x+1) p.stop ps-sum v x p.stop ps := by
      rw [sum,sum,Int.min_eq_right (by omega : p.stop≤x+1),Int.min_eq_right (by omega : p.stop≤x),
          Int.min_eq_right (by omega : l≤x+1),Int.min_eq_right d]
      omega
    rw [h,h];exact ih w.2.2 (by omega)

def Space (r b x k : Int) :=
  25*(52000000*r+1000000*b)-114000*x≤25*k ∧
  1238000000*r+27000000*b-70000*x≤27*k ∧
  29000000*r+1000000*b≤k

def Leaves (r b l k : Int) : List Piece → Prop
  | [] => Space r b l k
  | p::ps => Space r b l k ∧ Leaves r b p.stop (k-(p.head+p.tail)*(p.stop-l)) ps

theorem front (a : Leaves r b l k ps) : Space r b l k := by
  cases ps
  · exact a
  exact a.1

theorem convex (a : Space r b l k) (c : Space r b d (k-v*(d-l))) (m : l≤x) (n : x≤d) :
    Space r b x (k-v*(x-l)) := by
  have t (u o : Int) : (u-o*l≤0) → (u-o*d≤0) → (u-o*x≤0) := by
    intro i j
    by_cases e : 0≤o
    · have :=Int.mul_le_mul_of_nonneg_left m e;omega
    have :=Int.mul_le_mul_of_nonneg_left n (show 0≤-o by omega);grind
  unfold Space at *
  have :=t (25*(52000000*r+1000000*b-k-v*l)) (114000-25*v) (by grind) (by grind)
  have :=t (1238000000*r+27000000*b-27*(k+v*l)) (70000-27*v) (by grind) (by grind)
  have :=t (29000000*r+1000000*b-k-v*l) (-v) (by grind) (by grind)
  grind

theorem margin (w : Works r b l ps) (a : Leaves r b l k ps) (d : l≤x) (e : x≤8500*r) :
    Space r b x (k-sum Piece.head x l ps-sum Piece.tail x l ps) := by
  induction ps generalizing k l with
  | nil =>
    simp only [Works] at w
    rw [show x=l by omega]
    simpa [sum] using front a
  | cons p ps ih =>
    rw [sum,sum,Int.min_eq_right d]
    by_cases c : x≤p.stop
    · rw [Int.min_eq_left c,atLeft w.2.2 c,atLeft w.2.2 c]
      have h:=convex (v:=p.head+p.tail) a.1 (front a.2) d c
      rw [show k-(p.head*(x-l)+0)-(p.tail*(x-l)+0)=k-(p.head+p.tail)*(x-l) by grind]
      exact h
    rw [Int.min_eq_right (by omega : p.stop≤x)]
    have h:=ih w.2.2 a.2 (by omega)
    rw [show k-(p.head*(p.stop-l)+sum Piece.head x p.stop ps)-(p.tail*(p.stop-l)+sum Piece.tail x p.stop ps)=
       k-(p.head+p.tail)*(p.stop-l)-sum Piece.head x p.stop ps-sum Piece.tail x p.stop ps by grind]
    exact h
end E612.Moor
