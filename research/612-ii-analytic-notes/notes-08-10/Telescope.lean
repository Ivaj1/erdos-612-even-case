import Margins
import Gaps
/-! All indices refer to the original scalar word. -/
namespace E612.Balance
open HalfCore Excursion
open Ledger (Word)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {M r : Int} {a u g : HalfCore.Seq} {j n k l : Nat}

structure UnitPrice (r M : Int) (a g : HalfCore.Seq) : Prop where
  pos : 0<M
  eq : ∀ i, den (r-1) (a i)*g i=M

theorem priceExists (s : Word r a u) (pa : per n a) (hn : 0<n) :
    ∃ M g, UnitPrice r M a g ∧ per n g := by
  have hr := s.hr
  have dp (i : Nat) : 0<den (r-1) (a i) := by have := s.ha i; unfold den; omega
  obtain ⟨m,f,pos,eq⟩ := denom (u:=fun i => den (r-1) (a i))
    (n:=n) (by intro i; dsimp; rw [pa]) hn dp (fun _ => 1)
  simp only [Int.mul_one] at eq
  refine ⟨m,f,⟨pos,eq⟩,?_⟩
  intro i
  have z := eq (i+n)
  rw [pa] at z
  have b : den (r-1) (a i) * f (i+n) = den (r-1) (a i)*f i := z.trans (eq i).symm
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (dp i)) b

def tag (r M : Int) (a g : HalfCore.Seq) (j : Nat) :=
  pi (r-1) M (a (j+1)) (g (j+1)) - pi (r-1) M (a j) (g j)

def net (r M : Int) (a g : HalfCore.Seq) (j k : Nat) :=
  48*M*E r a j k-tag r M a g j+tag r M a g (j+k)

theorem plusNet (r M : Int) (a g : HalfCore.Seq) (j k l : Nat) :
    net r M a g j (k+l) = net r M a g j k + net r M a g (j+k) l := by
  unfold net E
  rw [join,show j+1+k=j+k+1 by omega,show j+(k+l)=j+k+l by omega,
    show ((k+l:Nat):Int)=(k:Int)+(l:Int) by omega]
  grind

def ready (r : Int) (a : HalfCore.Seq) (j : Nat) :=
  endSmall (r-1) (a (j+1)) ∧ endSmall (r-1) (a j)
def inner (r : Int) (a u : HalfCore.Seq) (j : Nat) :=
  a (j+1)≤9*(r-1) ∧ a (j+3)≤9*(r-1) ∧
  (14≤u (j+2) ∨ a (j+1)+a (j+3)≤9*r)

theorem window (s : Word r a u) (j : Nat) :
    Local (r-1) (a (j+1)) (a (j+3)) (u (j+1)) (u (j+2)) (u (j+3)) ∧
    a (j+1)-(u (j+2)-u (j+3))=a (j+4) ∧
    a (j+3)-(u (j+2)-u (j+1))=a j := by
  have := s.hr
  have h := s.triple j; have h' := s.triple (j+1); have h'' := s.triple (j+2)
  have p := Ledger.pair s j; have q := Ledger.pair s (j+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h' h'' q
  refine ⟨⟨by omega,s.ha _,s.ha _,s.hu j,s.hu (j+1),s.hu (j+2),?_,?_⟩,by omega,by omega⟩
  · rw [show a (j+1)+a (j+3)+(2*u (j+2)-27)*(r-1)+u (j+2)-18=
        2*r*u (j+2)-a (j+2) by grind]
    grind
  · rw [show a (j+1)+a (j+3)+(2*u (j+2)-27)*(r-1)+u (j+2)-18=
        2*r*u (j+2)-a (j+2) by grind]
    grind

theorem seeded (s : Word r a u) (h : 14≤u (j+2))
    (m : u (j+1)+u (j+2)+u (j+3)<27) : ready r a j ∧ ready r a (j+3) ∧ inner r a u j := by
  obtain ⟨l,v,w⟩ := window s j
  have b := outer l h m
  have c := outer (x:=a (j+3)) (z:=a (j+1)) (p:=u (j+3)) (w:=u (j+1)) (N:=r-1)
    ⟨l.pos,l.zp,l.xp,l.wp,l.qp,l.pp,by rw [Int.add_comm (a (j+3))]; exact l.pairR,
      by rw [Int.add_comm (a (j+3))]; exact l.pairL⟩ h (by omega)
  have := l.pp; have := l.wp; have := s.hr
  unfold ready inner
  unfold endSmall at *
  rw [show j+3+1=j+4 by omega]
  omega

theorem jumpOf {x a y t v N : Int} (hn : 15≤N) (hm : 0<M)
    (hx : 1≤x) (hy : 1≤y) (b : x≤9*N) (d : x-a=y)
    (gx : den N x*t=M) (gy : den N y*v=M) :
    Jump N M x a (-M*a-475*N^2*(t-v)) := by
  refine ⟨hn,hm,hx,by omega,b,?_⟩
  unfold prod
  rw [d]
  have e : (v-t)*(den N x*den N y)=4*M*a := by
    calc
      _ = den N x*(den N y*v)-den N y*(den N x*t) := by grind
      _ = _ := by rw [gx,gy]; unfold den; subst y; grind
  have := congrArg (fun i : Int => 475*N^2*i) e
  grind

theorem insideNet (s : Word r a u) (d : UnitPrice r M a g)
    (z : inner r a u j) : 0≤net r M a g j 3 := by
  obtain ⟨l,v,w⟩ := window s j
  have f := jumpOf l.pos d.pos l.xp (s.ha _) z.1 v (d.eq _) (d.eq _)
  have h := jumpOf l.pos d.pos l.zp (s.ha _) z.2.1 w (d.eq _) (d.eq _)
  have good := inside l f h (by rw [Int.sub_add_cancel]; exact z.2.2)
  have t : E r a j 3=u (j+2)-9 := by
    have y := s.triple (j+1)
    unfold E
    simp only [total,Nat.add_assoc,Nat.reduceAdd] at y ⊢
    omega
  unfold net tag pi
  rw [t,show j+3+1=j+4 by omega,←v,←w]
  grind
end E612.Balance
