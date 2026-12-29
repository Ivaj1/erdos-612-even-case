import CliffCross
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
open Flint Hill Bank Spire
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def Captured (r A B C D M z R m : Int) :=
  ∃ (u b X Y s n t o d h k : Int), 1≤u ∧ Shift (2945*u*r) b ∧
   Road r (Lane r b u) A B X Y s n ∧ Road r (Lane r b u) X Y C D t o ∧
   M=s+t ∧ End r b u C D z R m d h k ∧
     (Touch (2945*u*r) b (Loc u X Y) (Ht r u X Y) ∨ Touch (2945*u*r) b d h)

theorem covered (hr : 10000≤r) (g : openKey r A B K) (j : R≤z)
    (v : Window r D C y z R p q w) (i : Captured r A B C D M z R (p+q+w-27)) :
    Sea.bill (C-D) (z-R) (p+q+w-27)≤((K+2*M:Int):Rat) := by
  obtain ⟨u,b,X,Y,s,n,t,o,d,h,k,g1,c,l,a,rfl,e,peak⟩:=i
  have v0:=(Bank.ends l).1
  have v1:=(Bank.ends l).2.1
  have v2:=(Bank.ends a).2.1
  obtain ⟨Z,h0,h1⟩:=finalStep hr g1 c v2 j v e
  have G:=cat (follow hr g1 c a) Z
  have F:=follow hr g1 c l
  have J:=ticket g1 c v0.2 g
  apply toBill g1 v2.1.1 j e
  have eq : Duty u (s+t)=Duty u s+Duty u t := by unfold Duty;grind
  rcases peak with p0|p0
  · have :=collect c h0 v1.2.2.1 p0 F G J;omega
  have :=collect c h0 h1 p0 (cat F G) (by unfold Carry;omega : Carry (2945*u*r) b d h d h 0) J
  omega

def remaining (r : Int) := ∀ A B C D M N K y z R p q w, openKey r A B K →
  Road r (Flint.band r) A B C D M N → Window r D C y z R p q w → R≤z →
  ¬Captured r A B C D M z R (p+q+w-27) →
  Sea.bill (C-D) (z-R) (p+q+w-27)≤((K+2*M:Int):Rat)

theorem reduce (hr : 10000≤r) (s : remaining r) : Flint.holds r := by
  intro A B C D M N K y z R p q w g l v j
  by_cases a : Captured r A B C D M z R (p+q+w-27)
  · exact covered hr g j v a
  exact s _ _ _ _ _ _ _ _ _ _ _ _ _ g l v j a

theorem nineWords (hr : 10000≤r) (s : remaining r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) : r*9*n≤HalfCore.total a 0 n :=
  Flint.nine hr (reduce hr s) pos pa pu ha hu tr cc
end E612.Cliff
