import JuniperClip
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
variable {f : Nat → Pt}
theorem step (H : Range r t) (s : Slim r t) (a : Law r t W P)
    (l : Good r t A) (u : Good r t Z)
    (h : Check r t A X Y) (g : Check r t X Y Z) :
    toll r t P X Y-toll r t P Y Z≤Y.a-t*r := by
  have f:=place H h l g.1
  have k:=place H g h.1 u
  have j:=(compatible s f.rhs k.lhs).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  have q:=a.step _ _ _ _ _ k
  have w:=a.up X.a Y.a (load r t X Y.a (Large.tax r X Y))
    (limit r t-load r t Y X.a (Large.tax r Y X)) (by omega)
  unfold toll;omega

theorem add (H : Range r t) (s : Slim r t) (a : Law r t W P)
    (w : line r t f) (g : ∀ i, Good r t (f i)) (i n : Nat) :
    toll r t P (f (i+1)) (f (i+2))-toll r t P (f (i+n+1)) (f (i+n+2))≤
    (total (fun j=>(f j).a) (i+2) n-t*r*(n:Int)) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have z:=step H s a (g i) (g _) (w i) (w (i+1))
    have l:=ih (i+1)
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+1+n=i+(n+1) by omega,show i+1+1=i+2 by omega] at l
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem safe (H : Range r t) (s : Slim r t) (G : Band r t h W P) : ¬Counter r t := by
  intro e
  have e1:=degree H
  have e2:=G.radius 1 1 0
  obtain ⟨f,n,w,g,l⟩:=fromWord e (b:=4*(t*(3*r-1))+2*h+1) (by omega)
  have c:=add H s G.price w g 0 n
  have p (j : Nat) : -2*(t*(3*r-1))-h≤toll r t P (f j) (f (j+1)) ∧
      toll r t P (f j) (f (j+1))≤2*(t*(3*r-1))+h := by
    have :=G.base _ _ ⟨(g j).1,(g j).2.1⟩ ⟨(g (j+1)).1,(g (j+1)).2.1⟩
    unfold toll
    have :=G.radius (f j).a (f (j+1)).a (load r t (f j) (f (j+1)).a (Large.tax r (f j) (f (j+1))))
    omega
  have j1:=p 1;have j2:=p (n+1)
  rw [show (1:Nat)+1=2 by rfl] at j1
  rw [show n+1+1=n+2 by omega] at j2
  simp only [Nat.zero_add] at c
  omega

theorem criterion (H : Range r t) (s : Slim r t) (v : cover r t h) (z : 0≤h) :
    ¬Counter r t ↔ ∃ W P, Band r t h W P :=
  ⟨fun u=>narrow H s u v z,by rintro ⟨W,P,k⟩;exact safe H s k⟩

end E612.Juniper
