import CedarOffer
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}
variable {P : Price} {F : Cost} {D : Toll}

def flat (r t : Int) (D : Toll) := ∀ x Y i j, autoPay r t Y → D x Y i=D x Y j

theorem flatten (H : Range r t) (f : Share r t F D) :
    ∃ E, Share r t F E ∧ flat r t E := by
  classical
  obtain ⟨W,v⟩:=offers f
  let E : Toll := fun x Y i=>if r<Y.k ∧ autoPay r t Y then W x Y else D x Y i
  have l (X Y Z : Pt) (h : Check r t X Y Z)
      (p : Face r t X Y.a (Large.tax r X Y)) (k : Good r t Z) :
      E Y.a X (Large.tax r X Y)≤D Y.a X (Large.tax r X Y) := by
    unfold E
    split
    · exact optionLow H v h p k
    omega
  refine ⟨E,⟨f.rev,f.size,?_,?_,?_,?_⟩,?_⟩
  · intro x Y i
    unfold E
    split
    · rcases (v x Y).1 with e|⟨X,_,_,_,e⟩
      · have :=f.size x Y.a;omega
      rw [e];exact f.charge _ _ _
    exact f.charge _ _ _
  · intro x Y i s
    have :=f.small x Y i s;unfold E;split <;> omega
  · intro a Y b i j g k
    unfold E
    split
    · rename_i u
      exact optionHigh H f g k u.2 (v _ _).1 (v _ _).1
    exact f.budget _ _ _ _ _ g k
  · intro X Y Z b h a d
    have :=f.fund X Y Z b h a d
    have :=l X Y Z h a d.good;have :=l Z Y X h.rev d a.good
    omega
  · intro x Y i j u
    unfold E
    split
    · rfl
    by_cases c : Y.k≤r
    · rw [f.small _ _ _ c,f.small _ _ _ c]
    rename_i z
    exact False.elim (z ⟨by omega,u⟩)

theorem reduced (H : Range r t) (s : Slim r t) :
    ¬Counter r t ↔ ∃ F D, Share r t F D ∧ flat r t D := by
  constructor
  · intro h
    obtain ⟨F,D,f⟩:=(sharing H s).mp h
    exact ⟨F,flatten H f⟩
  rintro ⟨F,D,g,_⟩;exact paid H g

theorem bounds (f : Face r t X x i) (k : r<X.k) :
    (r-1)*X.u≤t*(3*r-1)-3 ∧ i<X.u := by
  have l:=f.good.2.2.2.2.2.1
  have h:=Int.mul_le_mul_of_nonneg_right (show r≤X.k-1 by omega)
    (show 0≤X.u by have :=f.good.2.2.1;omega)
  have :=f.outer;have :=f.other.1;have :=f.cap;have :=left_add X;have :=left_pos f.good
  rw [Int.sub_mul,Int.one_mul];omega

theorem bands9 (hr : 16≤r) (f : Face r 9 X x i) (k : r<X.k) :
    X.u≤28 ∧ i<X.u ∧ (14≤X.u → autoPay r 9 X) := by
  obtain ⟨l,b⟩:=bounds f k
  have a : X.u≤28 := by
    by_cases p : 29≤X.u
    · have :=Int.mul_le_mul_of_nonneg_left p (show 0≤r-1 by omega);omega
    omega
  refine ⟨a,b,?_⟩
  intro p
  have :=Int.mul_le_mul_of_nonneg_left p (show 0≤2*r-1 by omega)
  have :=f.good.2.2.2.2.1;unfold autoPay;omega

theorem bands10 (f : Face 12 10 X x i) (k : 12<X.k) :
    X.u≤31 ∧ i<X.u ∧ (16≤X.u → autoPay 12 10 X) := by
  have :=bounds f k;have :=f.good.2.2.2.2.1;unfold autoPay;omega
end E612.Cedar
