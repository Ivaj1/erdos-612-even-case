import MoorCoordinates
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Duty Face Aux facesFit)

theorem select (hr : 10000≤r) (g : 1≤i)
    (j : Finish r C D z R m i d h) (e : 0≤d) (v : 2*d≤17*(2945*i*r))
    (l : Split r i A B C D M N (score (2945*i*r) d h) a) (s : a≤ -675*(2945*i*r)) :
    Cliff.Captured r A B C D M z R m ∨ Captured r A B C D M z R m := by
  obtain ⟨X,Y,n,k,t,o,F,G,m0,n0,H,Q⟩:=l
  have p : 0<2945*i*r := Int.mul_pos (by omega) (by omega)
  by_cases y : -2700*(2945*i*r)≤a
  · left
    let b:=a+1350*(2945*i*r)
    have z0 : b≥a+1350*(2945*i*r) := by unfold b;omega
    obtain ⟨l,w⟩:=centralEnd j (centralFit e v H z0)
    refine ⟨675*i,b,X,Y,n,k,t,o,675000*d,675000*h,l,by omega,?_,
       relabel F (fun _ _ => centralLane g z0),relabel G (fun _ _ => centralLane g z0),m0,w,?_⟩
    · rw [coords];unfold Cliff.Shift b;omega
    rw [coords,coordsD,coordsH]
    rcases Q with h|h
    · exact Or.inl (centralHit h rfl)
    exact Or.inr (centralHit h rfl)
  right
  let b:=min (7*(675*(2945*i*r))) (-2700*(2945*i*r)-a)
  have z0 : b≤ -2700*(2945*i*r)-a := by unfold b;omega
  obtain ⟨l,w⟩:=lowerEnd j (lowerFit e v H z0)
  refine ⟨675*i,b,X,Y,n,k,t,o,675000*d,675000*h,l,by omega,?_,
    relabel F (fun _ _ => lowerLane g z0),relabel G (fun _ _ => lowerLane g z0),m0,w,?_⟩
  · rw [coords];unfold Shift b;omega
  rw [coords,coordsD,coordsH]
  by_cases eq : b=7*(675*(2945*i*r))
  · exact Or.inr (Or.inr eq)
  have r0 : b= -2700*(2945*i*r)-a := by unfold b at *;omega
  rcases Q with h|h
  · exact Or.inl (lowerHit h r0)
  exact Or.inr (Or.inl (lowerHit h r0))

theorem below (hr : 10000≤r) (g : openKey r A B K) (j : R≤z)
    (v : Window r D C y z R p q w) (i0 : 1≤i)
    (t : Finish r C D z R (p+q+w-27) i d h) (e : 0≤d) (u : 2*d≤17*(2945*i*r))
    (l : Split r i A B C D M N (score (2945*i*r) d h) a) (s : a≤ -675*(2945*i*r)) :
    Sea.bill (C-D) (z-R) (p+q+w-27)≤((K+2*M:Int):Rat) := by
  rcases select hr i0 t e u l s with c|c
  · exact Cliff.covered hr g j v c
  exact covered hr g j v c

def above (r : Int) := ∀ A B C D M N K y z R p q w i d h a, openKey r A B K →
  Window r D C y z R p q w → R≤z → 1≤i → Finish r C D z R (p+q+w-27) i d h →
  0≤d → 2*d≤17*(2945*i*r) → Split r i A B C D M N (score (2945*i*r) d h) a →
  -675*(2945*i*r)<a → Sea.bill (C-D) (z-R) (p+q+w-27)≤((K+2*M:Int):Rat)

theorem reduce (hr : 10000≤r) (s : above r) : Flint.holds r := by
  intro A B C D M N K y z R p q w g l v j
  obtain ⟨i,d,h,i0,t,e,u⟩:=finalChoice (Bank.ends l).2.1 j v
  obtain ⟨a,c⟩:=choose i (score (2945*i*r) d h) l
  by_cases o : a≤ -675*(2945*i*r)
  · exact below hr g j v i0 t e u c o
  exact s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g v j i0 t e u c (by omega)

theorem nineWords (hr : 10000≤r) (s : above r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) : r*9*n≤HalfCore.total a 0 n :=
  Flint.nine hr (reduce hr s) pos pa pu ha hu tr cc
end E612.Moor
