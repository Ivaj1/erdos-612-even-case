import Travel
import Cradle
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}

open Mixed
structure Scale (r : Int) where
  M : Int
  g : Int → Int
  pos : 0<M
  rule : ∀ X, 1≤X → X≤14*r → den (r-1) X*(g X)=M

theorem product (hr : 16≤r) (n : Nat) :
    ∃ M : Int, 0<M ∧ ∀ X : Int, 1≤X → X≤n → ∃ i, den (r-1) X*i=M := by
  induction n with
  | zero => exact ⟨1,by omega,by intros;omega⟩
  | succ n ih =>
    obtain ⟨m,h,k⟩ := ih
    let d := den (r-1) (n+1)
    have p : 0<d := by unfold d den;omega
    refine ⟨d*m,Int.mul_pos p h,?_⟩
    intro X a b
    by_cases t : X≤n
    · obtain ⟨i,g⟩ := k X a t
      exact ⟨d*i,by grind⟩
    rw [show X=(n:Int)+1 by omega]
    exact ⟨m,rfl⟩

theorem scaleExists (hr : 16≤r) : Nonempty (Scale r) := by
  obtain ⟨m,h,k⟩ := product hr (14*r).toNat
  have a (X : Int) : ∃ i, 1≤X → X≤14*r → den (r-1) X*i=m := by
    by_cases b : 1≤X ∧ X≤14*r
    · obtain ⟨i,e⟩ := k X b.1 (by omega)
      exact ⟨i,fun _ _ => e⟩
    exact ⟨0,by intros;omega⟩
  exact ⟨⟨m,fun X => Classical.choose (a X),h,fun X => Classical.choose_spec (a X)⟩⟩

def T (s : Scale r) (A B : Int) := val r s.M A B (s.g A) (s.g B)
theorem oddT (s : Scale r) (A B : Int) : T s B A= -T s A B := by unfold T val;grind

theorem bound (s : Scale r) (hr : 16≤r) (ha : 1≤A) (hb : 1≤B)
    (l : band r A B) : T s A B ≤ 4*s.M*reserve r A B := by
  have g := budget (N:=r-1) (by omega) s.pos ha hb (by rw [Int.sub_add_cancel];exact l)
    (s.rule A ha (by unfold band at l;omega)) (s.rule B hb (by unfold band at l;omega))
  rw [Int.sub_add_cancel] at g
  have e : r*(room2 r A B-30)≤reserve r A B := by
    have := Seams.nn (show 0≤r by omega) (show 0≤max 0 (room2 r A B-30)-(room2 r A B-30) by omega)
    unfold reserve;grind
  have hm := s.pos
  exact Int.le_trans g (Int.mul_le_mul_of_nonneg_left e (by omega))

theorem one (s : Scale r) (t : Step r L x y z R p q w) :
    T s R z-T s x L ≤ 48*s.M*cost r p q w := by
  have h := t.start; have g := t.finish
  have a := t.left; have b := t.right; have p1 := t.hx; have p2 := t.hL; have p3 := t.hR; have p4 := t.hz
  unfold lit at h g
  have e := transfer t s.pos (s.rule x p1 (by omega)) (s.rule R p3 (by omega))
    (s.rule z p4 (by omega)) (s.rule L p2 (by omega))
  have hr := t.hr
  have := mul (show 0≤3*r-1 by omega) e
  have := congrArg (fun k:Int => 16*s.M*k) a
  have := congrArg (fun k:Int => 16*s.M*k) b
  unfold T val cost
  grind (ringSteps := 160000)

theorem seedBand (t : Step r L x y z R p q w) (m : p+q+w<27) :
    band r x L ∧ band r R z := by
  obtain ⟨a,b,c⟩ := peak t m
  have h := t.hr;have v := t.triple; have l := t.left;have g := t.right
  have i := t.first;have j := t.last
  have loc : Local (r-1) x z p q w :=
    ⟨by omega,t.hx,t.hz,t.hp,t.hq,t.hw,
      by rw [show x+z+(2*q-27)*(r-1)+q-18=2*r*q-y by grind];grind,
      by rw [show x+z+(2*q-27)*(r-1)+q-18=2*r*q-y by grind];grind⟩
  have k := outer loc a m
  have k' := outer (x:=z) (z:=x) (q:=q) (w:=p) (p:=w) (N:=r-1)
    ⟨loc.pos,loc.zp,loc.xp,loc.wp,loc.qp,loc.pp,by rw [Int.add_comm z];exact loc.pairR,
      by rw [Int.add_comm z];exact loc.pairL⟩ a (by omega)
  have u := t.hp;have d := t.hw
  unfold endSmall at *
  unfold band; omega
end E612.Spine
