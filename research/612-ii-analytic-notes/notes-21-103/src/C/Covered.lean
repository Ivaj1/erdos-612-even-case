import InitialRange
import PairFinal
import TenPeriod

namespace E612.Cover
open HalfCore Large
set_option maxHeartbeats 2500000
variable {r t a b c x y z p q w k m : Int}

theorem grow (h : 1≤k) (x : Int) : max 0 (k*x) = k*max 0 x := by
  by_cases v : 0≤x
  · have := Int.mul_nonneg (show 0≤k by omega) v
    rw [show max 0 x=x by omega,show max 0 (k*x)=k*x by omega]
  have := Int.mul_nonneg (show 0≤k by omega) (show 0≤-x by omega)
  rw [Int.mul_neg] at this
  rw [show max 0 x=0 by omega, Int.mul_zero,show max 0 (k*x)=0 by omega]

theorem unit (h : 1≤k) (e : Contact r x y z p q w m) :
    Contact r (k*x) (k*y) (k*z) (k*p) (k*q) (k*w) m := by
  obtain ⟨u,v,b,c⟩ := e
  have f := Int.mul_lt_mul_of_pos_left u h
  have g := Int.mul_le_mul_of_nonneg_left v (show 0≤k by omega)
  have j := Int.mul_le_mul_of_nonneg_left c (show 0≤k by omega)
  unfold Contact
  rw [show k*x-(2*r-m)*(k*p)=k*(x-(2*r-m)*p) by grind,
    show k*z-(2*r-m)*(k*w)=k*(z-(2*r-m)*w) by grind, grow h, grow h]
  grind

theorem scale (h : 1≤k) (e : Counter r t) : Counter r (k*t) := by
  obtain ⟨n,f,g,n0,pf,pg,cap,hg,tri,pay,low⟩ := e
  refine ⟨n,(fun i => k*f i),(fun i => k*g i),n0,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;exact congrArg (fun x => k*x) (pf i)
  · intro i;exact congrArg (fun x => k*x) (pg i)
  · intro i
    have a0 := Int.mul_pos h (cap i).1
    have a1 := Int.mul_le_mul_of_nonneg_left (cap i).2 (show 0≤k by omega)
    grind
  · exact fun i => Int.mul_pos h (hg i)
  · intro i
    have := congrArg (fun z => k*z) (tri i)
    grind
  · intro i
    obtain ⟨d,t⟩ := pay i
    exact ⟨d,unit h t⟩
  have sum (j n : Nat) : total (fun i => k*f i) j n = k*total f j n := by
    induction n generalizing j with
    | zero => simp [total]
    | succ n ih => rw [total,total,ih,Int.mul_add]
  rw [sum]
  have := Int.mul_lt_mul_of_pos_left low h
  grind

theorem tenth (h : 500≤r) : Counter r 10 := by
  obtain ⟨n,f,g,n0,pf,pg,cap,hg,tri,pay,low⟩ := Ten.cyclic r h
  exact ⟨n,f,g,n0,pf,pg,by rw [show (10:Int)*(3*r-1)=30*r-10 by omega];exact cap,hg,tri,pay,low⟩

def lower (r t : Int) : Prop :=
  3≤r ∧ 216≤t ∨
  (r=3 ∧ 22≤t ∧ (74≤t ∨ t%5=2)) ∨
  (r=3 ∧ ∃ P H A B p q u v z w, Pairing.Params t P H A B p q u v z w ∧
    H+6*P+p+A+2*v-15*t<0) ∨ (500≤r ∧ t=10)

def down (r t : Int) := ∃ k j : Int, 1≤k ∧ t=k*j ∧ lower r j

theorem fails (d : down r t) : Counter r t := by
  obtain ⟨k,j,h,rfl,v⟩ := d
  apply scale h
  rcases v with ⟨a,b⟩|⟨rfl,b,c⟩|⟨rfl,P,H,A,B,p,q,u,v,z,w,f,s⟩|⟨a,rfl⟩
  · exact Pairing.combined a b
  · exact Pairing.rankThree b c
  · exact Pairing.period f s
  exact tenth a

theorem initial (hr : 2≤r) (ht : 1≤t) (h : t≤Analytic.upper r) : ¬Counter r t := by
  rintro ⟨n,f,g,n0,pf,pg,cap,hg,tri,pay,low⟩
  have u := Analytic.initialRange hr ht h n0 pf pg (fun i => (cap i).1) hg tri pay
  rw [Int.mul_comm t r] at low
  exact Int.not_lt.mpr u low

theorem onRegion (hr : 2≤r) (ht : 1≤t) (cover : t≤Analytic.upper r ∨ down r t) :
    (¬Counter r t) ↔ t≤Analytic.upper r := by
  constructor
  · intro h
    exact cover.resolve_right (fun d => h (fails d))
  exact initial hr ht

end E612.Cover

#check @E612.Cover.onRegion
#check @E612.Cover.fails
#print axioms E612.Cover.grow
#print axioms E612.Cover.unit
#print axioms E612.Cover.scale
#print axioms E612.Cover.tenth
#print axioms E612.Cover.fails
#print axioms E612.Cover.initial
#print axioms E612.Cover.onRegion
