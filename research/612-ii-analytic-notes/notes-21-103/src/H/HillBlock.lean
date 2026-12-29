import HillDivide
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

theorem twice (s : Word 9 r a u) (e : edge (chooseMark r a) i) (g : edge (chooseMark r a) (i+3))
    (f : diff u i=0) (h : diff u (i+3)=0) :
    r+110≤front r a i ∧ r+110≤rear r a (i+6) := by
  have b := make s e;have c:=make s g
  unfold diff at f h
  exact ⟨both b (by omega) c (by omega),both (flip c) (by omega) (flip b) (by omega)⟩

theorem cluster (s : Word 9 r a u) (v : segment (chooseMark r a) i (k+1))
    (lo : loss u i (k+1)=0) (l : ¬easy r u i) (z : ¬easy r u (i+3*k)) :
    goal r≤front r a i ∧ goal r≤rear r a (i+3*(k+1)) ∧
    (1≤earn u i (k+1) ∨ -16≤charge (fee r u) i (k+1) ∨
      (r+110≤front r a i ∧ r+110≤rear r a (i+3*(k+1)))) := by
  have e := atStep v lo (j:=0) (by omega)
  simp only [Nat.mul_zero,Nat.add_zero] at e
  have g := atStep v lo (j:=k) (by omega)
  have h := hard s e.1 e.2.1 l
  have h' := hard s g.1 g.2.1 z
  rw [show i+3*(k+1)=i+3*k+3 by omega]
  refine ⟨h.1,h'.2.1,?_⟩
  by_cases q : 1≤earn u i (k+1)
  · exact Or.inl q
  right
  cases k with
  | zero =>
    left;rw [charge,charge];grind
  | succ k =>
    right
    have t := atStep v lo (j:=1) (by omega)
    simp only [Nat.mul_one] at t
    have w := atStep v lo (j:=k) (by omega)
    rw [show i+3*(k+1)=i+3*k+3 by omega] at g
    have a1 := (twice s e.1 t.1 (by omega) (by omega)).1
    have a2 := (twice s w.1 g.1 (by omega) (by omega)).2
    rw [show i+3*(k+1)+3=i+3*k+6 by omega]
    exact ⟨a1,a2⟩

theorem piece {l b : Nat} (v : segment (chooseMark r a) i k) (j : l+b≤k) :
    segment (chooseMark r a) (i+3*l) b := by
  intro t f
  rw [show i+3*l+3*t=i+3*(l+t) by omega]
  exact v (l+t) (by omega)

theorem weigh (s : Word 9 r a u) (v : segment (chooseMark r a) i k)
    (lo : loss u i k=0) (c : charge (fee r u) i k<0) :
    ∃ j l : Int, 0≤j ∧ 0≤l ∧ j+l≤earn u i k ∧
       goal r≤front r a i+25*j ∧ goal r≤rear r a (i+3*k)+25*l ∧
       (j+l<earn u i k ∨ j+l≤3 ∨
       (r+110≤front r a i+25*j ∧ r+110≤rear r a (i+3*k)+25*l)) := by
  rcases divide r u i k with b|⟨l,b,t,ek,w,y,f,g⟩
  · have := (quick s v b).1
    have := Rat.intCast_le_intCast.mpr (nnEL u i k).1
    grind
  subst k
  obtain ⟨c1,e1,l1⟩:=breakAt u i (l+(b+1)) t (fee r u)
  obtain ⟨c2,e2,l2⟩:=breakAt u i l (b+1) (fee r u)
  have h := nnEL u i l;have j:=nnEL u (i+3*l) (b+1)
  have k1:=nnEL u (i+3*(l+(b+1))) t
  obtain ⟨x1,x2,x3⟩:=quick s (piece (l:=0) v (b:=l) (by omega)) w
  obtain ⟨y1,y2,y3⟩:=quick s (piece (l:=l+(b+1)) v (b:=t) (by omega)) y
  simp only [Nat.mul_zero,Nat.add_zero] at x1 x2 x3
  rw [show i+3*(l+(b+1))+3*t=i+3*(l+(b+1)+t) by omega] at y3
  rw [show i+3*(l+b)=i+3*l+3*b by omega] at g
  obtain ⟨t1,t2,t3⟩:=cluster s (piece (l:=l) v (b:=b+1) (by omega)) (by omega) f g
  rw [show i+3*l+3*(b+1)=i+3*(l+(b+1)) by omega] at t2 t3
  refine ⟨earn u i l,earn u (i+3*(l+(b+1))) t,h.1,k1.1,by omega,by omega,by omega,?_⟩
  rcases t3 with h3|h3|h3
  · left;omega
  · by_cases d : 4≤earn u i l+earn u (i+3*(l+(b+1))) t
    · have := Rat.intCast_le_intCast.mpr d;grind
    exact Or.inr (Or.inl (by omega))
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

end E612.Hill
