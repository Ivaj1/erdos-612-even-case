import OakEnds
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {P Q : Face} {H : Ticket}

def offers (r t : Int) (P : Face) (x : Int) :=
  x=0 ∨ ∃ J K y z, port r t (rev P) J ∧ pool r t J K z ∧ Due r t K y ∧
    y≤z ∧ z-y<loss t P ∧ x=loss t P-z+y

def PriceLaw (r t : Int) (H : Ticket) :=
  (∀ P I, port r t P I → 0≤H P ∧ H P≤loss t P) ∧
  ∀ P Q I J z, port r t P I → port r t Q J → pool r t I J z →
    H P-H (rev Q)≤z-loss t Q

theorem transmit (o : offers r t P x) (u : port r t P I) : Due r t I x := by
  rcases o with e|⟨J,K,y,z,v,f,c,a,d,k⟩
  · rw [e];exact .zero
  rw [k];exact .pass (actual u v (by omega)) f c a d

theorem obtainOffer (a : Due r t I x) :
    ∃ P, port r t P I ∧ offers r t P x := by
  cases a with
  | zero => exact ⟨none,True.intro,.inl rfl⟩
  | @pass I J K b z y e v q m k =>
    obtain ⟨P,p,l,g⟩:=represent e
    exact ⟨P,p,.inr ⟨J,K,y,z,l,v,q,m,by omega,by omega⟩⟩

theorem maxOffer (h : Quoin.Range r t) :
    ∃ H : Ticket, ∀ P, offers r t P (H P) ∧ (∀ x, offers r t P x → x≤H P) := by
  have a (P : Face) : ∃ z, offers r t P z ∧ ∀ x, offers r t P x → x≤z := by
    let f (x : Int):=offers r t P (-x)
    have u (x : Int) (v : f x) : 2-2*t≤x := by
      rcases v with l|⟨J,K,y,z,w,k,i,e,d,m⟩
      · have :=h.ht;omega
      have :=sizePort h w;rw [revLoss] at this;omega
    obtain ⟨z,y,g⟩:=Quoin.minInt u (show f 0 from .inl rfl)
    refine ⟨-z,y,?_⟩
    intro k e;have :=g (-k) (by unfold f;rw [Int.neg_neg];exact e);omega
  exact ⟨fun P=>Classical.choose (a P),fun P=>Classical.choose_spec (a P)⟩

theorem choosePrice (h : Quoin.Range r t) (v : Law r t) :
    ∃ H, PriceLaw r t H := by
  obtain ⟨H,m⟩:=maxOffer h
  refine ⟨H,?_,?_⟩
  · intro P I u
    have :=(m P).2 _ (.inl rfl)
    rcases (m P).1 with e|⟨_,_,_,_,_,_,_,a,d,j⟩
    · have :=sizePort h u;omega
    omega
  intro P Q I J z a b c
  have q:=transmit (m P).1 a
  have f:=v _ _ _ _ q c
  by_cases e : z-H P<loss t Q
  · have y : offers r t (rev Q) (loss t Q-z+H P) :=
      .inr ⟨J,I,H P,z,by rw [backFace];exact b,flip c,q,f,by rw [revLoss];omega,by rw [revLoss]⟩
    have :=(m (rev Q)).2 _ y;omega
  have :=(m (rev Q)).2 _ (.inl rfl);omega

theorem fromPrice (p : PriceLaw r t H) : Law r t := by
  have d : ∀ I x, Due r t I x → ∃ P, port r t P I ∧ x≤H P := by
    intro I x a
    induction a with
    | zero => exact ⟨none,True.intro,(p.1 none I True.intro).1⟩
    | @pass I J K b z y n q _ _ _ ih =>
      obtain ⟨Q,v,j⟩:=ih
      obtain ⟨P,l,m,w⟩:=represent n
      have :=p.2 Q (rev P) K J z v m (flip q)
      rw [backFace,revLoss] at this;exact ⟨P,l,by omega⟩
  intro I J x z a g;obtain ⟨P,k,w⟩:=d I x a
  have u:=p.2 P none I J z k True.intro g;have v:=p.1 none J True.intro
  rw [rev,loss] at u;rw [loss] at v;omega
end E612.Oak
