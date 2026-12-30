import OakScore
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {P Q : Face} {H : Ticket}

def divide (r t : Int) (H : Ticket) :=
  (∀ P I, port r t P I → 0≤H P ∧ H P + H (rev P) = 2*loss t P) ∧
  ∀ P Q I J z, port r t P I → port r t Q J → pool r t I J z →
    z<loss t P+loss t Q → H P+H Q≤2*z

def bill (t : Int) (H : Ticket) : Ticket :=
  fun P=>loss t P + H P - H (rev P)

theorem average (p : PriceLaw r t H) : divide r t (bill t H) := by
  constructor
  · intro P I u
    obtain ⟨J,v⟩:=reversePort u
    have :=p.1 _ _ u;have y:=p.1 _ _ v;rw [revLoss] at y
    unfold bill;rw [backFace,revLoss];omega
  intro P Q I J z u v g _
  have :=p.2 P Q I J z u v g
  have :=p.2 Q P J I z v u (flip g)
  unfold bill;omega

theorem atMost (p : divide r t H) (u : port r t P I) : H P≤2*loss t P := by
  obtain ⟨J,v⟩:=reversePort u
  have :=p.1 _ _ u;have :=p.1 _ _ v;omega

theorem full (p : divide r t H) (u : port r t P I) (v : port r t Q J)
    (g : pool r t I J z) : H P+H Q≤2*z := by
  by_cases y : z<loss t P+loss t Q
  · exact p.2 _ _ _ _ _ u v g y
  have :=atMost p u;have :=atMost p v;omega

theorem paidBy (p : divide r t H) (v : Due r t I x) :
    ∃ P, port r t P I ∧ 2*x≤H P := by
  induction v with
  | zero => exact ⟨none,True.intro,by have :=(p.1 none I True.intro).1;omega⟩
  | @pass I J K b z y n c _ _ _ ih =>
    obtain ⟨P,u,j⟩:=ih
    obtain ⟨Q,f,g,w⟩:=represent n
    have :=full p g u c;have :=p.1 _ _ f
    exact ⟨Q,f,by omega⟩

theorem conserved (p : divide r t H) : Law r t := by
  intro I J x z a d
  obtain ⟨P,u,w⟩:=paidBy p a
  have :=full (Q:=none) p u True.intro d
  have :=p.1 none J True.intro;omega

theorem division (h : Quoin.Range r t) (ht : t≤r) :
    ¬Counter r t ↔ ∃ H, divide r t H := by
  rw [equivalence h ht]
  constructor
  · intro v;obtain ⟨H,p⟩:=choosePrice h v;exact ⟨_,average p⟩
  rintro ⟨H,p⟩;exact conserved p

theorem pure (h : Quoin.Range r t) (ht : t≤r) :
    ¬Counter r t ↔ ∃ H, PriceLaw r t H := by
  rw [equivalence h ht];exact ⟨choosePrice h,fun ⟨_,p⟩=>fromPrice p⟩

theorem nineExact (hr : 16≤r) : ¬Counter r 9 ↔ ∃ H, divide r 9 H :=
  division ⟨by omega,by omega⟩ (by omega)

theorem twelveExact : ¬Counter 12 10 ↔ ∃ H, divide 12 10 H :=
  division ⟨by decide,by decide⟩ (by decide)
end E612.Oak
