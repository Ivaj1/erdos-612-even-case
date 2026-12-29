import ChannelBarrier
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (Seq)
variable {i j0 k n : Nat} {a u0 : Seq}
structure Line (r : Int) (n : Nat) where
  A : Seq
  B : Seq
  T : Seq
  Y : Seq
  P : Seq
  Q : Seq
  W : Seq
  step : ∀ i, i<n → Window 9 r (B i) (A i) (Y i) (B (i+1)) (A (i+1)) (P i) (Q i) (W i)
  left : ∀ i, i<n → IntegerSide r (A i) (B i) (P i) (Q i) (W i)
  right : ∀ i, i<n → IntegerSide r (B (i+1)) (A (i+1)) (W i) (Q i) (P i)
  cost : ∀ i, i<n → T (i+1)-T i=P i+Q i+W i-27

def tally (u0 : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | j+1 => tally u0 i j+level u0 (i+3*j)

def toLine {d : Nat} (s : Word r d a u0) (h : ∀ k, k≤n → light r a (i+3*k)) : Line r n where
  A k := a (i+3*k+1)
  B k := a (i+3*k)
  T := tally u0 i
  Y k := a (i+3*k+2)
  P k := u0 (i+3*k+1)
  Q k := u0 (i+3*k+2)
  W k := u0 (i+3*k+3)
  step k v := by
    have e := h (k+1) v
    rw [show i+3*(k+1)=i+3*k+3 by omega] at e ⊢
    exact (get s (h k (by omega)) e).1
  left k v := by
    have e := h (k+1) v
    rw [show i+3*(k+1)=i+3*k+3 by omega] at e
    exact (get s (h k (by omega)) e).2
  right k v := by
    intro hw hq hp
    obtain ⟨K,b,t,j,l⟩ := s.cc (i+3*k+2)
    rw [show i+3*k+2+1=i+3*k+3 by omega,hw] at t
    rw [show i+3*k+2+1=i+3*k+3 by omega,hw,hq] at l
    have g := s.tr (i+3*k+2)
    rw [show i+3*k+2+1=i+3*k+3 by omega,hw,show i+3*k+2+2=i+3*k+4 by omega] at g
    rw [show i+3*(k+1)=i+3*k+3 by omega,show i+3*k+3+1=i+3*k+4 by omega]
    exact ⟨K,by omega,by omega⟩
  cost k _ := by simp [tally,level];omega

variable (s : Line r n)
def forward (s : Line r n) (i : Nat) := Hot (s.P i) (s.Q i) (s.W i)
def reverse (s : Line r n) (i : Nat) := Hot (s.W i) (s.Q i) (s.P i)

theorem appendEnd {C D h : Int} (e : Ends r (s.A k) (s.B k) C D h) (lo : i≤k) (hi : k≤n) :
    Ends r (s.A i) (s.B i) C D (s.T k-s.T i+h) := by
  induction k generalizing h with
  | zero =>
    have : i=0 := by omega
    subst i;simpa using e
  | succ k ih =>
    by_cases v : i=k+1
    · subst i;simpa using e
    have f := Ends.more (s.step k hi) (s.left k hi) e
    have z := ih f (by omega) (by omega)
    have := s.cost k hi
    rw [show s.T (k+1)-s.T i+h=s.T k-s.T i+(s.P k+s.Q k+s.W k-27+h) by omega]
    exact z

theorem reflectEnd {C D h : Int} (e : Ends r (s.B i) (s.A i) C D h) (lo : i≤k) (hi : k≤n) :
    Ends r (s.B k) (s.A k) C D (s.T k-s.T i+h) := by
  induction k with
  | zero =>
    have : i=0 := by omega
    subst i;simpa using e
  | succ k ih =>
    by_cases v : i=k+1
    · subst i;simpa using e
    have f := Ends.more (flip (s.step k hi)) (s.right k hi) (ih (by omega) (by omega))
    have := s.cost k hi
    rw [show s.T (k+1)-s.T i+h=s.W k+s.Q k+s.P k-27+(s.T k-s.T i+h) by omega]
    exact f
end E612.Channel
