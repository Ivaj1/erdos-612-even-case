import SpruceTransfer
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

def offset (M F K : Rates) (n : Nat) := high (fun i=>M i+F i+K i) n

theorem minimal : offset M F K n≤z ↔ ∀i,i≤n → M i+F i+K i≤z := by
  unfold offset
  constructor
  · intro h i e;have :=leHigh (fun i=>M i+F i+K i) e;grind
  intro h
  obtain ⟨i,e,t⟩:=highAt (fun i=>M i+F i+K i) n;rw [t];exact h i e

theorem cumulative (V : Rates) (e : x≤y) (t : ∀j,x≤j → j<y → V j≤V (j+1)) : V x≤V y := by
  induction y with
  | zero => rw [show x=0 by omega];grind
  | succ y ih =>
    by_cases u : x=y+1
    · rw [u];grind
    have :=ih (by omega) (fun j l h=>t j l (by omega))
    have :=t y (by omega) (by omega)
    grind

theorem dominates (a : ∀j,j<n → M (j+1)-M j+K (j+1)-K j≤U (j+1)-U j)
    (b : ∀j,j<n → F j-F (j+1)≤U (j+1)-U j) :
    offset M F K n≤M 0+K 0+F n+U n-U 0 := by
  apply minimal.mpr
  intro i h
  have q:=cumulative (fun j=>U j-M j-K j) (show 0≤i by omega)
    (by intro j l t;have :=a j (by omega);grind)
  have z:=cumulative (fun j=>U j+F j) h (by intro j l t;have :=b j t;grind)
  grind

theorem plane (v : ∀j,j≤n → K j≤U j ∨ K j≤V j) :
    offset M F K n≤max (offset M F U n) (offset M F V n) := by
  apply minimal.mpr;intro j e
  have := (minimal (M:=M) (F:=F) (K:=U) (n:=n) (z:=offset M F U n)).mp (by grind) j e
  have := (minimal (M:=M) (F:=F) (K:=V) (n:=n) (z:=offset M F V n)).mp (by grind) j e
  have := v j e;grind

def Aline (M : Rates) (θ : Rat) (d : Nat) := M d/θ
def Bline (F : Rates) (θ L I : Rat) (d : Nat) := (L-F d-I)/θ
theorem touch (hn : x≤n) (hz : 0<t) (a : l≤K x)
    (d : offset M F K n≤z) : Aline M t x≤Bline F t z l x := by
  have :=minimal.mp d x hn
  unfold Aline Bline
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)];grind

theorem step (hz : 0<t)
    (v : M y-M x≤t*e) (u : F x-F y+l-g≤t*e) :
    Aline M t y≤Aline M t x+e ∧ Bline F t z g y≤Bline F t z l x+e := by
  unfold Aline Bline
  constructor
  all_goals
    apply Rat.le_of_mul_le_mul_right _ hz
    rw [Rat.add_mul,Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
    grind

theorem entry (hz : 0<t) (v : z≤F x+l+t*e) :
    Bline F t z l x≤e := by
  unfold Bline;apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (by grind)];grind

end E612.Spruce
