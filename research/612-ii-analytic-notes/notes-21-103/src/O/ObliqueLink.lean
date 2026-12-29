import ObliqueAxis
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

def thin := cell 1 1
theorem thinGood (hr : 120≤r) : Good r 9 thin ∧ thin.k=1 := by
  refine ⟨?_,by decide⟩
  exact basic (by decide) (by decide) (by omega) (by rw [show num 1 1=1 by decide];omega)

theorem thread (hr : 120≤r) (g : Good r 9 A) (f : A.k<2*r)
    (u : Good r 9 B) (v : B.k<2*r)
    (e : A.a+13*(n:Int)+B.a=27*r-9) :
    Segment r 9 A thin thin B (2*(n:Int)-8) := by
  obtain ⟨w,z⟩:=thinGood hr
  have b : thin.a=1:=rfl
  have c : thin.u=1:=rfl
  induction n generalizing A with
  | zero =>
    have t:=exactEdge w g u (by omega) (by omega) (by omega)
    rw [show 2*((0:Nat):Int)-8=thin.u-9 by omega]
    exact .one t
  | succ n ih =>
    let x:=27*r-9-A.a
    let y:=A.a+13
    have :=g.1;have :=u.1
    have hx : 1≤x := by unfold x;omega
    have hy : 1≤y := by unfold y;omega
    have e1 : x+y=27*r+4 := by unfold x y;omega
    have h : num x 14+num y 14≤2*r := by
      have :=(ceil_spec hx (by decide : (1:Int)≤14)).2.2.2
      have :=(ceil_spec hy (by decide : (1:Int)≤14)).2.2.2
      omega
    have :=(ceil_spec hx (by decide : (1:Int)≤14)).1
    have :=(ceil_spec hy (by decide : (1:Int)≤14)).1
    have p : Good r 9 (cell x 14) := basic hx (by decide) (by omega) (by omega)
    have q : Good r 9 (cell y 14) := basic hy (by decide) (by omega) (by omega)
    have l:=exactEdge w g p (by omega) (by simp only [cell];omega)
      (by simp only [cell,x];omega)
    have j:=exactEdge p w q (by simp only [cell];omega) h (by simp only [cell];omega)
    have t:=exactEdge q p w (by simp only [cell];omega) (by simp only [cell];omega)
      (by simp only [cell];omega)
    have k:=ih q (by simp only [cell];omega) (by simp only [cell,y];omega)
    rw [show 2*((n+1:Nat):Int)-8=thin.u-9+((cell x 14).u-9)+((cell y 14).u-9)+(2*n-8)
      by simp only [cell];omega]
    exact (((Segment.one l).join (.one j)).join (.one t)).join k

theorem link (hr : 120≤r) (g : 14≤d) (u : d≤8*r) (e : 13*(n:Int)+2*d+11=27*r) :
    feasible r (-d) d (5*(n:Int)+1-9*r) := by
  obtain ⟨w,z⟩:=thinGood hr
  have b : thin.a=1:=rfl
  have f:=rimGood hr (show 1≤d+1 by omega) (show (1:Int)≤1 by decide) (by omega)
  have t:=thread (n:=n) hr f (by simp only [rim];omega) f
    (by simp only [rim];omega) (by simp only [rim];omega)
  have a0:=grant (c:=5*(n:Int)+1-9*r) hr (show 1≤d+1 by omega) (show 1≤d+1 by omega)
    (by rw [b];omega) (by rw [b];omega) w w (by omega) (by omega) t (by omega)
  rw [show thin.a-(d+1)= -d by omega,show d+1-thin.a=d by omega] at a0
  exact a0.1
end E612.Oblique
