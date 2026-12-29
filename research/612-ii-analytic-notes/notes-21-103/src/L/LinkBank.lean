import LinkPrice
namespace E612.Link
open Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}



def fee (r : Int) (u : Harbor.Seq) (i : Nat) : Rat :=
  cost 9 r (u (i+1)) (u (i+2)) (u (i+3))
def exitBank (r : Int) (a : Harbor.Seq) (i : Nat) := bank r (a i) (a (i+1))/rate r
def entryBank (r : Int) (a : Harbor.Seq) (i : Nat) := bank r (a (i+1)) (a i)/rate r
def Balanced (r : Int) (a u : Harbor.Seq) (n : Nat) :=
  Bal n (chooseMark r a) (fee r u) (exitBank r a) (entryBank r a)

theorem rateOK (hr : 16≤r) : 0<rate r := by
  have := (scaling hr).1
  have := sq (eps r)
  unfold rate;grind

theorem cut (hr : 16≤r) (A B : Int) :
    rate r*(bank r A B/rate r)=bank r A B := by
  have := rateOK hr
  have := Rat.div_mul_cancel (a:=bank r A B) (b:=rate r) (by grind)
  grind

theorem iffBank (hr : 16≤r) :
    Feasible (chooseMark r a) (fee r u) (exitBank r a) (entryBank r a) g ↔
      Agreement r a u g := by
  have h:=rateOK hr
  constructor
  · intro f i
    refine ⟨fun l d => (f i).1 ⟨l,d⟩,?_,?_⟩
    · intro l d
      have z := Rat.mul_le_mul_of_nonneg_left ((f i).2.1 l d) (Rat.le_of_lt h)
      unfold exitBank at z
      rw [cut hr] at z
      exact z
    intro l d
    have z := Rat.mul_le_mul_of_nonneg_left ((f i).2.2 l d) (Rat.le_of_lt h)
    have := cut hr (a (i+4)) (a (i+3))
    unfold entryBank at z
    grind
  intro f i
  refine ⟨fun e => (f i).1 e.1 e.2,?_,?_⟩
  · intro l d
    apply Rat.le_of_mul_le_mul_left _ h
    unfold exitBank
    rw [cut hr]
    exact (f i).2.1 l d
  intro l d
  have := (f i).2.2 l d
  have := cut hr (a (i+4)) (a (i+3))
  apply Rat.le_of_mul_le_mul_left _ h
  unfold entryBank;grind

theorem globalEquivalence (s : Word 9 r a u) (d : Period n a) (c : Period n u) (pos : 0<n) :
    Balanced r a u n ↔ ∃ g, Period n g ∧ Agreement r a u g := by
  have t (i j : Nat) : u (i+n+j)=u (i+j) := by rw [show i+n+j=i+j+n by omega,c]
  have f : Period n (fee r u) := by intro i;unfold fee;rw [t,t,t]
  have x : Period n (exitBank r a) := by intro i;unfold exitBank;rw [show i+n+1=i+1+n by omega,d,d]
  unfold Balanced
  rw [iffPrice (choice s d).2.2 f x pos]
  simp only [iffBank s.hr]

theorem meanWord (s : Word 9 r a u) (d : Period n a) (c : Period n u) (pos : 0<n)
    (h : Balanced r a u n) : (n:Rat)*9*r≤sum n (widths a) := by
  obtain ⟨g,gp,v⟩:=(globalEquivalence s d c pos).1 h
  exact Bridge.mean s d c gp v

open HalfCore
theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (h : Balanced r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  obtain ⟨g,gp,v⟩:=(globalEquivalence a0 pa pu pos).1 h
  exact Bridge.nine hr pos pa pu ha hu tr cc gp v

end E612.Link
