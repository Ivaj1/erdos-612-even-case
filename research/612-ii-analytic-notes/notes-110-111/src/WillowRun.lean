import WillowApply
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

def bill (v : Seq) (i : Nat) := need v (i+1)-cash v i
def partSum (v : Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | m+1 => bill v i+partSum v (i+2) m
def trail (v : Seq) (i j : Nat) := ∀ m : Nat,m<j →
  0<need v (i+2*m+1) ∧ 0<partSum v i (m+1)
def urgent (v : Seq) (i : Nat) := 0<bill v i ∧ 0<cash v (i+2)
def after (v : Seq) := rem v (move v)

theorem recBill (p : per n v) (i : Nat) :
    bill (after v) i=bill v (i+3)+move v (i+1)-move v (i+3) := by
  have h:=special p
  unfold bill after
  rw [(parts h i).2.1,(parts h (i+1)).1]
  simp only [Nat.add_assoc,Nat.reduceAdd];omega

theorem recPart (p : per n v) (i j : Nat) :
    partSum (after v) i j=partSum v (i+3) j+move v (i+1)-move v (i+1+2*j) := by
  induction j generalizing i with
  | zero => simp [partSum]
  | succ j ih =>
    rw [partSum,partSum,ih,recBill p,
      show i+2+3=i+3+2 by omega,show i+2+1=i+3 by omega,
      show i+3+2*j=i+1+2*(j+1) by omega];omega

theorem previous (p : per n v) (o : urgent (after v) i) :
    urgent v (i+1) ∧ move v (i+1)≤bill v (i+1) := by
  have h:=special p
  have a:=o.1;have b:=o.2
  rw [recBill p] at a
  unfold after at b;rw [(parts h (i+2)).2.1] at b
  have s:=(parts h (i+1)).1
  have t : 0<need (after v) (i+1):=by
    have d:=o.1;unfold bill cash at d;omega
  unfold after at t;rw [s] at t
  have nn : 0≤cash v (i+3):=by unfold cash;omega
  have ng : 0≤need v (i+4):=by unfold need;omega
  unfold urgent
  unfold move bill at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  unfold transfer at *
  omega

theorem extend (p : per n v) (o : urgent (after v) i) (g : trail (after v) i j) :
    trail v (i+1) (j+1) := by
  obtain ⟨a,b⟩:=previous p o
  have l:=a.1
  intro m u
  cases m with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,partSum,Int.add_zero]
    exact ⟨by unfold bill cash at l;omega,l⟩
  | succ m =>
    obtain ⟨e,f⟩:=g m (by omega)
    unfold after at e;rw [(parts (special p) _).1] at e
    rw [recPart p] at f
    have h:=((special p).2 (i+2*m+1+2)).1
    have h':=((special p).2 (i+1+2*(m+1))).1
    rw [partSum,show i+1+2=i+3 by omega,
        show i+1+2*(m+1)+1=i+2*m+1+3 by omega];omega

theorem history (p : per n v) (j m : Nat)
    (o : urgent (rounds v j) i) (g : trail (rounds v j) i m) :
    trail v (i+j) (j+m) := by
  induction j generalizing i m with
  | zero => simpa [rounds] using g
  | succ j ih =>
    have l:=(basic p j).1
    have b:=ih (i:=i+1) (m+1) (previous l o).1 (extend l o g)
    rw [show i+1+j=i+(j+1) by omega,show j+(m+1)=j+1+m by omega] at b;exact b

theorem trace (p : per n v) (o : urgent (rounds v j) i) :
    trail v (i+j) (j+1) := by
  apply history p j 1 o
  intro m h
  have :=o.1
  rw [show m=0 by omega]
  simp only [Nat.mul_zero,Nat.add_zero,partSum,Int.add_zero]
  exact ⟨by unfold bill cash at this;omega,this⟩


end E612.Willow
