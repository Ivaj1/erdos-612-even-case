import RillProject
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness


def g1 (A B : Int) : Wall := ⟨-7,-15,-490000+2500*A,-490000+2500*B⟩
def g2 (A B : Int) : Wall := ⟨-24,-75,-2150000+12500*A,-2150000+12500*B⟩
def g3 (A B : Int) : Wall := ⟨-2,-15,-250000+2500*A,-250000+2500*B⟩
def third (A B : Int) : List Wall :=
  if A=B then [] else [g1 A B,g2 A B,g3 A B]

def error (p q w : Int) := if p+q+w≤27 then (100:Int) else 1000
def leftWall (p q w : Int) : Wall :=
  let c:=p*(2*q-27)*10000+error p q w
  ⟨q-p,q-2*p,c,c⟩
def rightWall (p q w : Int) : Wall :=
  let c:=w*(2*q-27)*10000+error p q w
  ⟨-w,q-2*w,c,c⟩
def sides (A B p q w : Int) : List Wall :=
  ⟨0,-1,0,0⟩::leftWall p q w::rightWall p q w::third A B

structure Gap (r b A B u v n : Int) : Prop extends Mix r b A B u v n where
  top : raster B≤grade r b
  after : r<b → 4<B
  eqB : A≠B → A*u+B*v=4*n*b

theorem floorOk (m : Gap r b A B u v n)
    (e : Fit (k*r) (k*b) (k*j) y p q w) :
    ∀ h∈third A B,h.valid u v n k j y := by
  intro t a
  unfold third at a
  split at a
  · simp at a
  next h =>
    have :=congrArg (fun z=>k*z) (m.eqB h)
    have :=congrArg (fun z=>k*z) m.eq
    have :=m.den
    obtain ⟨c,d,g⟩:=e.low.2.2
    have :=Int.mul_le_mul_of_nonneg_left c (show 0≤n by omega)
    have :=Int.mul_le_mul_of_nonneg_left d (show 0≤n by omega)
    have :=Int.mul_le_mul_of_nonneg_left g (show 0≤n by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;>simp only [Wall.valid,g1,g2,g3] <;>grind

theorem pairOk (m : Gap r b A B u v n)
    (e : Fit (k*r) (k*b) (k*j) y p q w) :
    (leftWall p q w).valid u v n k j y ∧ (rightWall p q w).valid u v n k j y := by
  have ne : 0≤n := by have :=m.den;omega
  have :=congrArg (fun z=>k*z) m.eq
  have :=congrArg (fun z=>p*(2*q-27)*k*z) m.eq
  have :=congrArg (fun z=>w*(2*q-27)*k*z) m.eq
  simp only [Wall.valid,leftWall,rightWall,error]
  split
  next h =>
    have :=Int.mul_le_mul_of_nonneg_left (e.tight h).1 ne
    have :=Int.mul_le_mul_of_nonneg_left (e.tight h).2 ne
    grind
  have :=Int.mul_le_mul_of_nonneg_left e.left ne
  have :=Int.mul_le_mul_of_nonneg_left e.right ne
  grind

theorem sidesOk (m : Gap r b A B u v n)
    (e : Fit (k*r) (k*b) (k*j) y p q w) :
    ∀ h∈sides A B p q w,h.valid u v n k j y := by
  intro t a
  simp only [sides,List.mem_cons] at a
  rcases a with rfl|rfl|rfl|f
  · have :=Int.mul_nonneg (show 0≤n by have :=m.den;omega) e.pos
    simp only [Wall.valid];grind
  · exact (pairOk m e).1
  · exact (pairOk m e).2
  exact floorOk m e _ f

def hull (A B p q w : Int) : Slice :=
  let xs:=sides A B p q w
  applyUpper (rightWall p q w) xs (applyUpper (leftWall p q w) xs beginSlice)

theorem hullOk (m : Gap r b A B u v n) (h : 0<k)
    (e : Fit (k*r) (k*b) (k*j) y p q w) :
    (hull A B p q w).ok u v n j := by
  have s:=sidesOk m e
  have t:=pairOk m e
  exact upperOk m.toMix h _ _ t.2 s _ (upperOk m.toMix h _ _ t.1 s _ (initial m.toMix h e))

end E612.Rill
