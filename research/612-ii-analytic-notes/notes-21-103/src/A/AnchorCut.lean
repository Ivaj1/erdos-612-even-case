import AnchorRepeat
namespace E612.Anchor
open Large Boxes Seat
set_option maxHeartbeats 4300000
set_option linter.unusedVariables false
variable {r t d n₀ e m u z x y p h j : Int} {f g : Boxes.Vec} {k n i : Nat} {X Y Z A B : Pt}

open HalfCore (per total around)

def point (f g : Vec) (i : Nat) := triple (f i) (g i)
def block (d : Int) : Pt := ⟨2*d,5*d,1⟩

theorem atEach (a : Boxes.Good r (t*(3*r-1)) n f g)
    (b : ∀ i, f i≤2*(t*(3*r-1))) (i : Nat) :
    Check r t (point f g i) (point f g (i+1)) (point f g (i+2)) := by
  obtain ⟨m,c,v,w,l⟩ := a.cc i
  have h := a.hg (i+1)
  obtain ⟨e,h1⟩ := Boxes.ceil h (f (i+1))
  have i1 := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le c h1) (show 0≤g (i+1) by omega)
  have i2 := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le e v) (show 0≤g (i+1) by omega)
  have z : (f (i+1)-1)/g (i+1)+1=m := by omega
  have p := Int.ediv_nonneg (show 0≤f (i+1)-1 by have := a.hf (i+1);omega) (show 0≤g (i+1) by omega)
  have := a.hf (i+1); have := b (i+1); have := a.tr i
  unfold Check Large.Good tax; simp only [point,triple,z];omega

theorem make (e : ∀ i, Check r t (point f g i) (point f g (i+1)) (point f g (i+2)))
    (h : 0<k) (i : Nat) :
    Segment r t (point f g i) (point f g (i+1)) (point f g (i+k)) (point f g (i+k+1))
      (total g (i+1) k-t*k) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases v : k=0
    · subst k; simp only [total,Int.natCast_succ,Int.natCast_zero,Int.zero_add,Int.add_zero,Int.mul_one]; exact Segment.one (e i)
    have s := ih (by omega) (i+1)
    have y := (Segment.one (e i)).join s
    rw [show i+1+k=i+(k+1) by omega] at y
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show g (i+1)+total g (i+1+1) k-(t*k+t)=
      (point f g (i+1)).u-t+(total g (i+1+1) k-t*k) by simp only [point,triple];omega]
    exact y

theorem padPoint (d0 : 0<d) (eq : f i=2*d) (h : g i=5*d) :
    point f g i=block d := by
  unfold point triple block;rw [eq,h]
  have := Boxes.ceil (show 0<5*d by omega) (2*d)
  have z : (2*d-1)/(5*d)=0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [z];rfl

theorem extract (s : Setup r t p h j) (c : Counter r t) (M : Int) :
    ∃ u, Segment r t (block (t*(3*r-1))) (block (t*(3*r-1)))
      (block (t*(3*r-1))) (block (t*(3*r-1))) u ∧ u<M ∧ 3∣u := by
  let d := t*(3*r-1)
  have d0 : 0<d := Int.mul_pos s.ht (by have := s.hr;omega)
  obtain ⟨n,f,g,a,b,e,l⟩ := prepare s c (min M 0)
  have tr : ∀ i, f i+f (i+1)+f (i+2)=d+g (i+1) := a.tr
  have h0 := tr 0; have h1 := tr 1
  have u : ∀ i, i<4 → f i=2*d := e
  simp only [Nat.reduceAdd] at h0 h1
  have q1 := u 0 (by decide); have q2 := u 1 (by decide);have q3 := u 2 (by decide);have q4 := u 3 (by decide)
  have j1 := padPoint d0 q2 (show g 1=5*d by omega)
  have j2 := padPoint d0 q3 (show g 2=5*d by omega)
  have lab : per n (fun i => f i) := a.pf
  have pm (i : Nat) : point f g (i+n)=point f g i := by unfold point;rw [a.pf,a.pg]
  have m := make (atEach a b) a.hn 1
  rw [show 1+n+1=2+n by omega,pm 2,pm 1,show (1:Nat)+1=2 by decide,j1,j2,around a.pg] at m
  have sum (i k : Nat) :
      total f i k+total f (i+1) k+total f (i+2) k=d*k+total g (i+1) k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih =>
      rw [total,total,total,total,Int.natCast_succ,Int.mul_add,Int.mul_one]
      have := ih (i+1);have := tr i
      rw [show i+2+1=i+1+2 by omega];omega
  have f0 := sum 0 n
  rw [around a.pf 0,around a.pf (0+1),around a.pf (0+2),around a.pg] at f0
  refine ⟨_,m,?_,total f 0 n-r*t*n,?_⟩ <;> unfold d at f0 <;> grind
end E612.Anchor
