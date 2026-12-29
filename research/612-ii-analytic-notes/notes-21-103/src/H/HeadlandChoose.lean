import HeadlandCross
namespace E612.Headland
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Face Aux facesFit Last conic)
open Moor (Finish coords coordsD coordsH coordsZ relabel level)

def score (r d h : Int) :=
  max (max (33075*r-3375*d-675*h) (29025*r-1890*d-675*h)) (16875*r-675*h)

def mark (r i x L : Int) := score (2945*i*r) (2945*i*(x-L)) (i*phi r x L)

def Below (r i a x L : Int) := Flint.band r x L ∧ mark r i x L≤a


def Split (r i A B C D M N k a : Int) :=
  ∃ (X Y s n t o : Int), Road r (Below r i a) A B X Y s n ∧
       Road r (Below r i a) X Y C D t o ∧ M=s+t ∧ N=n+o ∧ k≤a ∧ (a=mark r i X Y ∨ a=k)

theorem choose (i k : Int) (u : Road r (Flint.band r) A B C D M N) :
    ∃ a, Split r i A B C D M N k a := by
  induction u with
  | @stop A B h =>
    let a:=max k (mark r i A B)
    have z : Below r i a A B:=⟨h,by unfold a;omega⟩
    exact ⟨a,A,B,0,0,0,0,.stop z,.stop z,rfl,rfl,by unfold a;omega⟩
  | @move L x y z R p q w C D M N h s t ih =>
    obtain ⟨a,X,Y,l,n,v,o,c,e,m,b,k0,u⟩:=ih
    by_cases g : mark r i x L≤a
    · exact ⟨a,X,Y,p+q+w-27+l,max 0 (27-p-q-w)+n,v,o,.move ⟨h,g⟩ s c,e,by omega,by omega,k0,u⟩
    have j : Below r i (mark r i x L) x L:=⟨h,by omega⟩
    have f:=relabel (Q:=Below r i (mark r i x L)) (Bank.chain c e) (by
      intro A B h; exact ⟨h.1,Int.le_trans h.2 (by omega)⟩)
    exact ⟨mark r i x L,x,L,0,0,_,_,.stop j,.move j s f,by omega,by omega,by omega,Or.inl rfl⟩


theorem relate (g : 0≤r) : Moor.score r d h ≤ score r d h+135*r := by
  unfold Moor.score score;omega

theorem subroad {P : Region} (u : Road r P A B C D M N)
    (li : ∀ x y, P x y → Flint.band r x y ∧ Moor.mark r i x y≤s)
    (h : k≤s) : ∃ a, Moor.Split r i A B C D M N k a ∧ a≤s := by
  induction u with
  | @stop A B v =>
    let a:=max k (Moor.mark r i A B)
    have w:=li _ _ v
    have z : Moor.Below r i a A B:=⟨w.1,by unfold a;omega⟩
    exact ⟨a,⟨A,B,0,0,0,0,.stop z,.stop z,rfl,rfl,by unfold a;omega⟩,by unfold a;omega⟩
  | @move L x y z R p q w C D M N h0 s0 t ih =>
    obtain ⟨a,⟨X,Y,l,n,v,o,c,e,m,b,k0,u⟩,f⟩:=ih
    have d:=li _ _ h0
    by_cases g : Moor.mark r i x L≤a
    · exact ⟨a,⟨X,Y,p+q+w-27+l,max 0 (27-p-q-w)+n,v,o,.move ⟨d.1,g⟩ s0 c,e,by omega,by omega,k0,u⟩,f⟩
    have j : Moor.Below r i (Moor.mark r i x L) x L:=⟨d.1,by omega⟩
    have F:=relabel (Q:=Moor.Below r i (Moor.mark r i x L)) (Bank.chain c e) (by
      intro A B h; exact ⟨h.1,Int.le_trans h.2 (by omega)⟩)
    exact ⟨Moor.mark r i x L,⟨x,L,0,0,_,_,.stop j,.move j s0 F,by omega,by omega,by omega,Or.inl rfl⟩,d.2⟩
end E612.Headland
