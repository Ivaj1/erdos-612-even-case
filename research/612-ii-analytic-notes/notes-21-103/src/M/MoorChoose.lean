import MoorBand
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Duty Face Aux facesFit)

def score (r d h : Int) :=
  max (max (32400*r-3078*d-675*h) (28250*r-1750*d-675*h)) (16875*r-675*h)

def mark (r i x L : Int) := score (2945*i*r) (2945*i*(x-L)) (i*phi r x L)

def Below (r i a x L : Int) := Flint.band r x L ∧ mark r i x L≤a

theorem relabel {P Q : Region} (u : Road r P A B C D M N) (j : ∀ x y, P x y → Q x y) :
    Road r Q A B C D M N := by
  induction u with
  | stop v => exact .stop (j _ _ v)
  | move v w _ ih => exact .move (j _ _ v) w ih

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

inductive Finish (r C D z R m : Int) : Int → Int → Int → Prop where
| stop (h : 0≤m) : Finish r C D z R m 1 (2945*1*(C-D)) (1*phi r C D)
| slice (h : m<0) : Finish r C D z R m ((C-D)+(z-R)) 0
    (15*(2945*(z-R)*D+2945*(C-D)*z))

theorem finalChoice (i0 : Flint.band r C D) (j : R≤z)
    (v : Window r D C y z R p q w) :
    ∃ i d h, 1≤i ∧ Finish r C D z R (p+q+w-27) i d h ∧ 0≤d ∧ 2*d≤17*(2945*i*r) := by
  by_cases a : 0≤p+q+w-27
  · exact ⟨1,_,_,by decide,.stop a,by unfold Flint.band at i0;omega⟩
  have e:=Flint.short v.toStep (by omega)
  have :=v.left;have :=v.right
  unfold Flint.suit at e
  have h : 0<(C-D)+(z-R) :=by omega
  have :=Int.mul_nonneg (show 0≤2945*((C-D)+(z-R)) by omega) (show 0≤r by have :=v.hr;omega)
  exact ⟨(C-D)+(z-R),_,_,by omega,.slice (by omega),by omega⟩
end E612.Moor
