import SpruceHalt
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

theorem periodic (b : per n v) :
    per n (hole v) ∧ per n (fun i => last v i-first v (i+1)) := by
  have h : per n (cash v) := by intro i;unfold cash;rw [b]
  have x : per n (need v) := by intro i;unfold need;rw [b]
  have y : per n (due v) := by
    intro i;unfold due;rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,x,h,h]
  have q : per n (send v) := by intro i;unfold send;rw [y,h]
  have f : per n (last v) := by
    intro i;unfold last;rw [show i+n+2=i+2+n by omega,y,h,q]
  have g : per n (first v) := by
    intro i;unfold first;rw [show i+n+2=i+2+n by omega,y,f]
  constructor
  · intro i;unfold hole;rw [show i+n+1=i+1+n by omega,x,y]
  intro i;dsimp only;rw [show i+n+1=i+1+n by omega,f,g]

theorem window (v : Seq) (i j : Nat) :
    total v (i+4) j=total (hole v) (i+3) j-total (rest v) i j+
     (last v (i+j)-first v (i+j+1))-(last v i-first v (i+1)) := by
  induction j generalizing i with
  | zero => simp only [total,Nat.add_zero];omega
  | succ j ih =>
    have H:=ih (i+1)
    rw [show i+1+4=i+4+1 by omega,show i+1+3=i+3+1 by omega,
        show i+1+j=i+(j+1) by omega] at H
    rw [total,total,total,H]
    have :=account v i
    rw [show i+2=i+1+1 by omega] at this;omega

theorem cycle (b : per n v) : total v 0 n=total (hole v) 0 n-total (rest v) 0 n := by
  obtain ⟨a,s⟩:=periodic b
  have h:=s 0
  dsimp only at h
  have e:=window v 0 n
  rw [around b,around a] at e
  omega

theorem totalNonneg (v : Seq) (k : ∀ i, 0≤v i) (i j : Nat) : 0≤total v i j := by
  induction j generalizing i with
  | zero => exact Int.le_refl _
  | succ j ih => exact Int.add_nonneg (k _) (ih _)

theorem upper (c : Briar.Field r d M n a u w) (b : Law r a u v n) :
    total v 0 n≤total (hole v) 0 n := by
  have :=totalNonneg (rest v) (fun i=> by rw [spare c b];omega) 0 n
  have :=cycle b.pv;omega

theorem exact (c : Briar.Field r (t*(3*r-1)) M n a u w) :
    (3*r-1)*(r*t*n-total a 0 n)=
      total (hole (bal r a u)) 0 n-total (rest (bal r a u)) 0 n ∧
      ∀ i,0≤rest (bal r a u) i := by
  have b:=origin c.toScalar
  refine ⟨(calcTotal c.toScalar rfl).symm.trans (cycle b.pv),fun i=>?_⟩
  rw [spare c b];omega

end E612.Spruce
