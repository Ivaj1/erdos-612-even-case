import CedarPrice
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

variable {v : Nat → Pt} {P : Price}

def toll (r t : Int) (P : Price) (X Y : Pt) :=
  P X.a Y.a (load r t X Y.a (Large.tax r X Y))

theorem step (H : Range r t) (s : Slim r t) (a : Tariff r t P)
    (l : Good r t A) (u : Good r t Z)
    (h : Check r t A X Y) (g : Check r t X Y Z) :
    toll r t P X Y-toll r t P Y Z≤2*(Y.a-t*r) := by
  have f:=place H h l g.1
  have k:=place H g h.1 u
  have j:=(compatible s f.rhs k.lhs).mpr ⟨Int.le_refl _,Int.le_refl _⟩
  have q:=a.ask _ _ _ _ _ k
  have w:=a.up X.a Y.a (load r t X Y.a (Large.tax r X Y))
    (limit r t-load r t Y X.a (Large.tax r Y X)) (by omega)
  rw [a.rev Z.a Y.a, show limit r t-(limit r t-load r t Y Z.a (Large.tax r Y Z))=
    load r t Y Z.a (Large.tax r Y Z) by omega] at q
  unfold toll;omega

theorem add (H : Range r t) (s : Slim r t) (a : Tariff r t P)
    (w : line r t v) (g : ∀ i, Good r t (v i)) (i n : Nat) :
    toll r t P (v (i+1)) (v (i+2))-toll r t P (v (i+n+1)) (v (i+n+2))≤
    2*(total (fun j=>(v j).a) (i+2) n-t*r*(n:Int)) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    have z:=step H s a (g i) (g _) (w i) (w (i+1))
    have l:=ih (i+1)
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    rw [show i+1+n=i+(n+1) by omega,show i+1+1=i+2 by omega] at l
    rw [show i+2+1=i+1+2 by omega]
    omega

theorem safe (H : Range r t) (s : Slim r t) (a : Tariff r t P) : ¬Counter r t := by
  intro e
  have b : 0≤bound r t := by have :=a.short 1 1 1;omega
  obtain ⟨u,n,h,g,l⟩:=fromWord e (b:=bound r t+1) (by omega)
  have c:=add H s a h g 0 n
  have p (X Y : Pt) : -bound r t≤toll r t P X Y ∧ toll r t P X Y≤bound r t :=
    a.short _ _ _
  have :=p (u 1) (u 2);have :=p (u (0+n+1)) (u (0+n+2))
  simp only [Nat.zero_add] at c
  simp only [Nat.zero_add] at *
  omega

theorem criterion (H : Range r t) (s : Slim r t) :
    ¬Counter r t ↔ ∃ P, Tariff r t P :=
  ⟨full H s,by rintro ⟨_,a⟩;exact safe H s a⟩
end E612.Cedar
