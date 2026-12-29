import BoxSurgery
namespace E612.Seat
open Large Boxes
set_option maxHeartbeats 5400000
set_option linter.unusedVariables false
variable {r t p h j c u v w x y z : Int} {X Y Z A B : Pt} {n k : Nat}

structure Setup (r t p h j : Int) : Prop where
  hr : 2≤r
  ht : 1≤t
  hp : 2≤p
  hh : 1≤h
  bound : h≤r
  high : h≤2*(t*(3*r-1))
  len : j=t*(3*r-1)+1-h
  fit : j+p-1≤2*r*p
  small : j≤2*(t*(3*r-1))

theorem nine (a : 16≤r) : Setup r 9 14 1 (27*r-9) := by constructor <;> omega
theorem ten (a : 10≤r) : Setup r 10 15 5 (30*r-14) := by constructor <;> omega

def seat (h : Int) : Pt := ⟨h,1,h⟩
def endOK (r t h : Int) (X : Pt) := Large.Good r t X ∧ X.k≤2*r-h
def port (r t p h j : Int) (X : Pt) :=
  endOK r t h X ∧ j-X.a≤(2*r-h)*p ∧ 2*X.a≤j

theorem seated (s : Setup r t p h j) (a : endOK r t h Z) (b : endOK r t h X)
    (e : Z.a+X.a=j) : Check r t Z (seat h) X := by
  have top := s.len;have := s.hh;have := s.bound;have := s.high
  obtain ⟨⟨_,_,hu,_,_,_,l⟩,k⟩ := a
  obtain ⟨⟨_,_,hv,_,_,_,m⟩,i⟩ := b
  have := Int.mul_le_mul_of_nonneg_right k (show 0≤Z.u by omega)
  have := Int.mul_le_mul_of_nonneg_right i (show 0≤X.u by omega)
  unfold Check Large.Good tax; simp only [seat,Int.mul_one];omega

theorem nextEnd (s : Setup r t p h j) (l : 1≤x) (b : x≤j) (m : x≤(2*r-h)*p) :
    endOK r t h (triple x p) := by
  have hp := s.hp;have := s.small;have := s.hh
  have k := Boxes.ceil (show 0<p by omega) x
  have a := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le k.1 m) (show 0≤p by omega)
  have g : 0≤(x-1)/p := Int.ediv_nonneg (by omega) (by omega)
  unfold endOK Large.Good;simp only [triple];omega

theorem interior (s : Setup r t p h j) (a : endOK r t h (triple x p))
    (e : x+y=j+p-1) : Check r t (seat h) (triple x p) (triple y p) := by
  refine ⟨a.1,?_,?_⟩
  · simp only [seat,triple];have := s.len;omega
  have m := a.2; have b := a.1.2.2.2.2.2.2;have cap := s.fit
  unfold tax; simp only [seat,triple,Int.mul_one] at *
  rw [Int.sub_mul];omega

theorem bridge (s : Setup r t p h j) (a : endOK r t h Z) (b : endOK r t h X)
    (l : j-Z.a≤(2*r-h)*p) (m : j-X.a≤(2*r-h)*p)
    (e : Z.a+X.a+(p-1)*(n:Int)=j) :
    Segment r t Z (seat h) (seat h) X (1-t+(2*p+1-3*t)*(n:Int)) := by
  induction n generalizing Z with
  | zero =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero] at e ⊢
    exact Segment.one (seated s a b e)
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at e
    have hp := s.hp;have h1 := a.1.1;have h2 := b.1.1
    have w := Int.mul_nonneg (show 0≤p-1 by omega) (show 0≤(n:Int) by omega)
    have d := nextEnd s (x:=j-Z.a) (by omega) (by omega) l
    have f := nextEnd s (x:=Z.a+(p-1)) (by omega) (by omega) (by omega)
    have ft := ih f (by simp only [triple];omega) (by simp only [triple];omega)
    have q := Segment.one (seated s a d (by simp only [triple];omega))
    have i := Segment.one (interior (y:=Z.a+(p-1)) s d (by omega))
    have j0 := Segment.one (Check.rev (interior (y:=j-Z.a) s f (by omega)))
    have k := q.join (i.join (j0.join ft))
    simp only [seat,triple] at k
    rw [Int.natCast_succ,Int.mul_add (2*p+1-3*t),Int.mul_one]
    rw [show 1-t+((2*p+1-3*t)*(n:Int)+(2*p+1-3*t))=
      1-t+(p-t+(p-t+(1-t+(2*p+1-3*t)*(n:Int)))) by omega]
    exact k
end E612.Seat
