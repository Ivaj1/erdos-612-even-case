import SprucePrice
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

def pulseM (c : Rat) (i : Nat) := if i<2 then (0:Rat) else c
def pulseF (c : Rat) (i : Nat) := if i=0 then c else 0
def flat (_ : Nat) := (0:Rat)

theorem strictGain (z : Rat) (h : 0<z) :
    offset (pulseM z) (pulseF z) flat 2=z ∧
    ∀ U : Rates, (∀j,j<2 → pulseM z (j+1)-pulseM z j≤U (j+1)-U j) →
      (∀j,j<2 → pulseF z j-pulseF z (j+1)≤U (j+1)-U j) →
      2*z≤U 2-U 0 := by
  constructor
  · simp [offset,high,pulseM,pulseF,flat];grind
  intro U a b
  have d:=a 1 (by decide)
  have t:=b 0 (by decide)
  simp [pulseM,pulseF] at d t;grind

def gM (z : Rat) (i : Nat) := if i=0 then z else 3*z
def gB (z : Rat) (i : Nat) := if i=0 then z else 4*z
def direct (A B : Rates) (h : Nat) := high (fun i=>min (A i) (B i)) h

theorem mustCouple (z : Rat) (h : 0<z) :
    Admissible (gM z) (gB z) (gM z) (gB z) 0 1 0 ∧
    value (gM z) (gB z) 0=z ∧ value (gM z) (gB z) 1=z ∧
    direct (gM z) (gB z) 1-direct (gM z) (gB z) 0=2*z := by
  refine ⟨by intro i _ _;grind,?_⟩
  simp [value,direct,high,row,low,gM,gB];grind

theorem finish (S : Nat → State) (W : Nat → Rat)
    (h : ∀i,i≤k → Okay P n (S i))
    (edge : ∀i,i<k → Edge P (S i) (S (i+1)) (W (i+1)-W i))
    (paid : ∀i,i≤(S 0).height →
        P.charged n i≤P.fee i (S 0).d+(S 0).I+P.theta i*z)
    (end0 : ∀i,i≤(S k).height → 0≤P.mass i (S k).d) :
    W 0-W k≤z := by
  have u:=route S W (fun j v=>h j (by omega)) edge
  have v:=ticket paid
  have w:=pay (h k (by omega)) end0
  grind

end E612.Spruce
