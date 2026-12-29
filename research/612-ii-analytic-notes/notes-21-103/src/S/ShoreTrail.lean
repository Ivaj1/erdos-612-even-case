import ShoreBox
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
abbrev Series := Nat → Int
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

structure Trail (r : Int) (n : Nat) (a b t : Series) : Prop where
  on : ∀ i, i≤n → 1≤b i ∧ b i≤a i ∧ sector r (a i) (b i)
  go : ∀ i, i<n → pivot r (t i) (a i) (b i) (a (i+1)) (b (i+1))

def mass (a b t : Series) (n : Nat) :=
    3*HalfCore.total t 0 n-27*(n:Int)+(a n-b n)-(a 0-b 0)
def push (x : Int) (a : Series) : Series
  | 0 => x
  | i+1 => a i

theorem trim (s : Trail r n a b t) (e : k≤n) : Trail r k a b t :=
  ⟨fun j h => s.on j (by omega),fun j h => s.go j (by omega)⟩

theorem extra (a b t : Series) (n : Nat) :
    mass a b t (n+1)=mass a b t n+(b n+t n-b (n+1)+t n+(a (n+1)+t n-a n)-27) := by
  unfold mass;rw [HalfCore.join]
  simp only [HalfCore.total,Nat.zero_add]
  omega

theorem shift (t : Series) (x : Int) (i n : Nat) :
    HalfCore.total (push x t) (i+1) n=HalfCore.total t i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [HalfCore.total,HalfCore.total,push,ih]

theorem pack (s : Trail r n a b t) :
    ∃ N, Road r upper (a 0) (b 0) (a n) (b n) (mass a b t n) N := by
  induction n with
  | zero =>
    have h : mass a b t 0=0 := by unfold mass;rw [HalfCore.total];omega
    rw [h];exact ⟨0,.stop (s.on 0 (by omega)).2.1⟩
  | succ n ih =>
    obtain ⟨J,h⟩:=ih (trim s (by omega))
    have w := s.go n (by omega)
    have v := chain h (.move (P:=upper) (s.on n (by omega)).2.1 w
      (.stop (s.on (n+1) (by omega)).2.1))
    rw [Int.add_zero,Int.add_zero] at v
    rw [extra];exact ⟨_,v⟩

theorem unpack (g : Road r upper A B C D M N) (b : 1≤B) (e : sector r A B) :
    ∃ n a l t, Trail r n a l t ∧ a 0=A ∧ l 0=B ∧ a n=C ∧ l n=D ∧ mass a l t n=M := by
  induction g with
  | @stop A B h =>
    refine ⟨0,fun _ => A,fun _ => B,fun _ => 0,⟨fun _ _=> ⟨b,h,e⟩,fun _ _=>by omega⟩,rfl,rfl,rfl,rfl,?_⟩
    unfold mass;rw [HalfCore.total];omega
  | @move L x y z R p q w C D M N h s g ih =>
    obtain ⟨n,a,l,t,u,v,b0,g1,g2,m⟩:= ih s.hz s.finish
    refine ⟨n+1,push x a,push L l,push q t,?_,rfl,rfl,g1,g2,?_⟩
    · constructor
      · intro j dj
        cases j with
        | zero => exact ⟨b,h,e⟩
        | succ j => exact u.on j (by omega)
      intro j dj
      cases j with
      | zero =>
        simp only [push,v,b0]
        exact fixed s
      | succ j => exact u.go j (by omega)
    unfold mass at m ⊢
    rw [HalfCore.total,shift t q 0 n]
    simp only [push]
    have := s.right;have := s.left
    omega

theorem step (s : Trail r n a b t) (j : k<n) :
    2*mass a b t (k+1)-a (k+1)+b (k+1)≥2*mass a b t k-a k+b k+4 := by
  have :=speed (s.go k j);rw [extra];omega

theorem past (s : Trail r n a b t) (j : k≤n) :
    2*mass a b t n-a n+b n≥2*mass a b t k-a k+b k+4*((n:Int)-k) := by
  induction n with
  | zero => have : k=0:=by omega
            subst k;omega
  | succ n ih =>
    by_cases e : k=n+1
    · subst k;omega
    have := ih (trim s (by omega)) (by omega)
    have := Shore.step s (by omega : n<n+1)
    omega
end E612.Shore
