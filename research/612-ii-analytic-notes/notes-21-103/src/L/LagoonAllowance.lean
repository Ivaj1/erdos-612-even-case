import LagoonExact
import SeaFull
namespace E612.Lagoon
open Bridge Bank Hill Reef Lake
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V M N I J : Int}
variable {P : Int → Int → Rat}

def allowed (r A B C D k : Int) :=
  B≤A ∧ D≤C ∧ 0≤k ∧ k+2≤A-C ∧ k+1≤D-B ∧
  576*(A-C)+2016*k≤g7 r D-g7 r B ∧
  2*(A-C)+17*k≤17*(D-B) ∧
  (0<k → ∃ p q w y z R v, Window r B A y z R p q w ∧
    v=27-p-q-w ∧ k≤v ∧ (q-w)*k≤(A-C)*v ∧ (q-p)*k≤(D-B)*v ∧
    576*(v*A-k*(q-w))+g7 (v*r) (v*B+k*(q-p))≤v*(576*C+g7 r D))

theorem budget (s : Stage r A B C D p q w k N) (g : 2*A≤15*r) :
    allowed r A B C D k := by
  have t:=Lake.first s
  have v:=Lake.order s
  have :=estimate (by omega) (paid s) g
  refine ⟨s.start,by omega,s.debit,v.1,v.2.1,by omega,bound s,?_⟩
  intro l
  obtain ⟨y,z,R,u,_⟩:=s.step
  exact ⟨p,q,w,y,z,R,27-p-q-w,u,rfl,by omega,(ratio s).1,(ratio s).2,charged s g rfl⟩

def ready (r A B b : Int) := ∀ y z R p q w, Window r B A y z R p q w → R≤z →
   Sea.bill (A-B) (z-R) (p+q+w-27)≤(b:Rat)

inductive Sweep (r : Int) : Int → Int → Int → Int → Int → Prop where
| stop {A B : Int} (d : B≤A) : Sweep r A B A B 0
| move {A B X Y C D k j : Int} (v : allowed r A B X Y k)
    (u : Sweep r X Y C D j) : Sweep r A B C D (k+j)

theorem reduce {o : Nat} (s : Descent r A B C D k N o) (g : 2*A≤15*r) :
    Sweep r A B C D k := by
  induction s with
  | stop v => exact .stop v
  | move a b ih =>
    have v:=Lake.order a;have :=a.debit
    exact .move (budget a g) (ih (by omega))

theorem finish (g : 2*A≤15*r) (u : ∀ C D k, Sweep r A B C D k → ready r C D (b-2*k)) :
    Sea.funded r A B b := by
  intro C D k N o y z R p q w t s h
  exact u _ _ _ (reduce t g) _ _ _ _ _ _ s h

def arrivals (r : Int) := ∀ A B X Y h N y z R p q w,
    1≤A → 1≤B → sector r A B →
    Below r A B X Y h N h → Window r Y X y z R p q w → p+q+w≤26 →
    ∀ C D k, Sweep r X Y C D k → ready r C D (2*h-tag r A B-2*k)

theorem entry (v : arrivals r) : Sea.everyPeak r := by
  intro A B l i j X Y h N y z R p q w a s d
  exact Or.inr (Or.inr (finish (Bank.size s.toStep d).2.2.1
    (v A B _ _ _ _ _ _ _ _ _ _ l i j a s d)))

open HalfCore Harbor Link
theorem criterion {a u : Harbor.Seq} {n : Nat} (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (ok : arrivals r) : r*9*n≤HalfCore.total a 0 n :=
  Sea.assembly hr pos pa pu ha hu tr cc (entry ok)
end E612.Lagoon
