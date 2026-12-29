import CoveCount
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

structure Move where
  p : Int
  q : Int
  w : Int
deriving DecidableEq

namespace Move
def dx (e : Move) := e.q-e.w
def dy (e : Move) := e.q-e.p
def fee (e : Move) := e.p+e.q+e.w-27
def bill (e : Move) := max 0 (-e.fee)
def light (e : Move) := 1≤e.w ∧ e.w≤e.p ∧ 14≤e.q ∧ e.q<118 ∧ e.p≤e.q ∧ e.w≤7
def test (r A B C D : Int) (e : Move) :=
   e.light ∧ fit r e.q A B e.p ∧ fit r e.q D C e.w

theorem angles {e : Move} (h : e.light) :
    0≤e.dy ∧ e.dy≤e.dx ∧ 14≤e.q ∧ e.q<118 ∧
    (e.p≤13 → (e.q,e.p)∈keys true) ∧ (e.q,e.w)∈keys false := by
  simp only [keymem]
  unfold light at h
  unfold dx dy
  simp only [ite_true,Bool.false_eq_true,ite_false];omega
end Move

def sum (g : Move → Int) : List Move → Int
| [] => 0
| e::s => g e+sum g s

theorem sumPerm {s t : List Move} (u : List.Perm s t) (g : Move → Int) : sum g s=sum g t := by
  induction u with
  | nil => rfl
  | cons h p ih => simp [sum,ih]
  | swap a b t => rw [sum,sum,sum,sum];omega
  | trans j k h i => exact h.trans i

theorem sumDirs {s : List Move} (g : ∀ e∈s, e.light) :
    0≤sum Move.dy s ∧ sum Move.dy s ≤ sum Move.dx s := by
  induction s with
  | nil => simp [sum]
  | cons h s ih =>
    have := ih (fun e v => g e (List.mem_cons_of_mem _ v))
    have := Move.angles (g h (by simp))
    rw [sum,sum];omega

def Follows (r C D : Int) : Int → Int → List Move → Prop
| A,B,[] => A=C ∧ B=D ∧ B≤A
| A,B,e::s =>
  B≤A ∧ Window r B A (27*r-9+e.q-A-(B+e.dy)) (B+e.dy) (A-e.dx) e.p e.q e.w ∧
    Follows r C D (A-e.dx) (B+e.dy) s

theorem road {s : List Move} (f : Follows r C D A B s) :
    Road r upper A B C D (sum Move.fee s) (sum Move.bill s) := by
  induction s generalizing A B with
  | nil =>
    rw [Follows] at f
    obtain ⟨rfl,rfl,h⟩:=f
    exact .stop h
  | cons e s ih =>
    rw [Follows] at f
    rw [sum,sum,show e.bill=max 0 (27-e.p-e.q-e.w) by unfold Move.bill Move.fee;omega]
    exact .move f.1 f.2.1 (ih f.2.2)

theorem rectangle {s : List Move}
    (hr : 16≤r) (h : sector r A B) (b : 1≤B) (f : D≤C)
    (ad : ∀ e∈s, e.test r A B C D)
    (ex : A-C=sum Move.dx s) (ey : D-B=sum Move.dy s) :
    Follows r C D A B s := by
  induction s generalizing A B with
  | nil =>
    rw [sum] at ex ey
    have : C=A := by omega
    have : D=B := by omega
    rw [Follows]; omega
  | cons e s ih =>
    obtain ⟨u,g,j⟩:=ad e (by simp)
    have k:=Move.angles u
    have v:=sumDirs (s:=s) (fun x z => (ad x (List.mem_cons_of_mem _ z)).1)
    rw [sum] at ex ey
    let X:=A-e.dx
    let Y:=B+e.dy
    have h1 : 1≤B ∧ B≤Y ∧ Y≤D ∧ D≤C ∧ C≤X ∧ X≤A := by unfold X Y;omega
    have st : sector r X Y := by unfold sector at h ⊢;unfold X Y;omega
    have c :=enough hr k.2.2.1
    have h2 : Window r B A (27*r-9+e.q-A-Y) Y X e.p e.q e.w := by
      apply (rule hr k.2.2.1 (by omega) (by omega) b (by omega) h st (by omega)
        (by unfold Y Move.dy;omega) (by unfold X Move.dx;omega)).mpr
      exact ⟨better c (by omega) (by omega) (by omega) b (by omega) (by omega) (by omega) g,
        better c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) j⟩
    have a1 : ∀ v∈s, v.test r X Y C D := by
      intro v d
      obtain ⟨m,x,z⟩:=ad v (List.mem_cons_of_mem _ d)
      have :=enough hr (Move.angles m).2.2.1
      exact ⟨m,better this (by omega) (by omega) (by omega) b (by omega) (by omega) (by omega) x,z⟩
    have endp := ih st (by omega) a1 (by unfold X;omega) (by unfold Y;omega)
    rw [Follows];exact ⟨by omega,h2,endp⟩

theorem reorder {s u : List Move}
    (hr : 16≤r) (h : sector r A B) (b : 1≤B) (f : D≤C)
    (ad : ∀ e∈s, e.test r A B C D)
    (ex : A-C=sum Move.dx s) (ey : D-B=sum Move.dy s)
    (ord : List.Perm s u) :
    Follows r C D A B u := by
  apply rectangle hr h b f (fun e g => ad e (ord.mem_iff.mpr g))
  · rw [←sumPerm ord];exact ex
  rw [←sumPerm ord];exact ey
end E612.Cove
