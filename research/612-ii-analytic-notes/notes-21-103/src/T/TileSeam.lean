import TileBase
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}

def top (W : Nat → Tile) (i : Nat) :=
  max (W i).f (max (W (i+1)).e (max (W (i+2)).c (max (W (i+3)).b (W (i+4)).a)))
def move (r t : Int) (T V : Tile) := T.f-t*r+need V.head T.last
def fare (r t : Int) (W : Nat → Tile) (i : Nat) := move r t (W i) (W (i+1))
def Loop (r t : Int) (n : Nat) (W : Nat → Tile) :=
  0<n ∧ (∀ i, W (i+n)=W i) ∧ ∀ i, Local r (t*(3*r-1)) (W i)

theorem upper (p : ∀ i, Local r d (W i)) (i : Nat) :
    top W i≤2*d := by
  have := (p i).f0.2;have := (p (i+1)).e0.2
  have := (p (i+2)).c0.2;have := (p (i+3)).b0.2;have := (p (i+4)).a0.2
  unfold top; omega

theorem combine (p : ∀ i, Local r d (W i)) (i : Nat) :
    Local r d (window (top W) i) := by
  apply larger (p (i+4)) _ _ _ _ _ (upper p i) (upper p (i+1)) (upper p (i+2)) (upper p (i+3)) (upper p (i+4))
  all_goals simp only [window,top,Nat.add_assoc,Nat.reduceAdd];omega

theorem periodic (v : ∀ i, W (i+n)=W i) : per n (top W) := by
  intro i
  have z (k : Nat) : W (i+n+k)=W (i+k) := by rw [show i+n+k=i+k+n by omega,v]
  unfold top;rw [v i,z,z,z,z]

def h1 (W : Nat → Tile) (i : Nat) := max 0 ((W (i+1)).a-(W i).b)
def h2 (W : Nat → Tile) (i : Nat) := max 0 ((W (i+1)).b-(W i).c)
def h3 (W : Nat → Tile) (i : Nat) := max 0 ((W (i+1)).c-(W i).e)
def h4 (W : Nat → Tile) (i : Nat) := max 0 ((W (i+1)).e-(W i).f)

theorem envelope (W : Nat → Tile) (i : Nat) :
    top W i≤(W i).f+h4 W i+h3 W (i+1)+h2 W (i+2)+h1 W (i+3) := by
  simp only [top,h1,h2,h3,h4,Nat.add_assoc,Nat.reduceAdd];omega

theorem transport (W : Nat → Tile) (r t : Int) (i n : Nat) :
    total (top W) i n-t*r*n+total (h1 W) i n+total (h2 W) i n+total (h3 W) i n≤
      total (fare r t W) i n+total (h1 W) (i+3) n+total (h2 W) (i+2) n+total (h3 W) (i+1) n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have l := envelope W i
    have a : fare r t W i=(W i).f-t*r+h1 W i+h2 W i+h3 W i+h4 W i := by
      simp only [fare,move,Tile.head,Tile.last,need,h1,h2,h3,h4];omega
    have v := ih (i+1)
    simp only [total,Int.natCast_succ,Int.mul_add,Int.mul_one,Nat.add_assoc,Nat.reduceAdd] at v ⊢
    omega

theorem loopPay (v : ∀ i, W (i+n)=W i) (r t : Int) :
    total (top W) 0 n-t*r*n≤total (fare r t W) 0 n := by
  have z (i : Nat) : W (i+n+1)=W (i+1) := by rw [show i+n+1=i+1+n by omega,v]
  have s : per n (h1 W) := by intro i;unfold h1;rw [z,v]
  have m : per n (h2 W) := by intro i;unfold h2;rw [z,v]
  have a : per n (h3 W) := by intro i;unfold h3;rw [z,v]
  have q := transport W r t 0 n
  rw [around s (0+3),around m (0+2),around a (0+1)] at q
  omega

theorem negative (h : Loop r t n W) (loss : total (fare r t W) 0 n<0) : Large.Counter r t := by
  obtain ⟨a,v,p⟩ := h
  have q := recover a (periodic v) (combine p)
  have := loopPay v r t
  exact ⟨n,top W,_,a,q.pf,q.pg,fun i=>⟨q.hf i,upper p i⟩,q.hg,q.tr,q.cc,by omega⟩
end E612.Fold
