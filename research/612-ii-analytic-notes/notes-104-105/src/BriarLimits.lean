import BriarTax
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t M : Int} {a u g : Seq} {i k n j m : Nat}

def ceiling (u g : Seq) (i : Nat) :=
  roof (u (i+2)-u (i+1)-u (i+3)) (unit g i) (unit g (i+2)) (unit g (i+4))
    -2*u (i+2)*unused g (i+1)

theorem invoice (f : Field r d M n a u g) (i : Nat) :
    bill u g i ≤ ceiling u g i := by
  unfold bill ceiling
  apply Int.sub_le_sub_right
  apply leveled (by unfold unit;omega) (by unfold unit;omega) (by unfold unit;omega)
  all_goals
    intro e
    have gu : 0<g (i+2) := by unfold unit at e;omega
    have y:=f.adj (i+1)
    rw [show i+1+1=i+2 by omega] at y
    have z:=f.adj (i+2)
    rw [show i+2+1=i+3 by omega] at z
    have b:= (direction f (i+1)).2 (by omega)
    have c:= (direction f (i+3)).2 (by omega)
    have l:=f.triple i
    have q:=f.triple (i+1)
    have w:=f.triple (i+2)
    rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at q
    rw [show i+2+1=i+3 by omega,show i+2+2=i+4 by omega] at w
  · intro t
    have :=(direction f i).1 (by unfold unit at t;omega)
    have m:=corner f.hr (f.hu (i+3)) (f:=u i) (h:=u (i+1)) (q:=u (i+2))
      (by rw [Int.mul_sub];omega)
    omega
  · intro t
    have :=(direction f (i+4)).1 (by unfold unit at t;omega)
    exact corner f.hr (f.hu _) (by rw [Int.mul_sub];omega)
  · intro t v
    have :=(direction f i).1 (by unfold unit at t;omega)
    have :=(direction f (i+4)).1 (by unfold unit at v;omega)
    obtain ⟨m,_,s,_,j⟩:=f.ct (i+1)
    rw [show i+1+1=i+2 by omega] at s j
    rw [show i+1+2=i+3 by omega] at j
    have h:=(direction f _).1 gu
    have fs:=paid (f.hu (i+2)) (f.hu (i+1)) h s (by omega) b
    have gs:=paid (f.hu (i+2)) (f.hu (i+3)) h s (by omega) c
    by_cases d' : u (i+1)+u (i+3)≤u i+u (i+4)
    · have :=Int.mul_le_mul_of_nonneg_left d' (show 0≤r by have :=f.hr;omega)
      simp only [Int.mul_add] at this;omega
    omega

theorem chargeSum (f : Field r d M n a u g) (i k : Nat) :
    total (bill u g) i k ≤ total (ceiling u g) i k := by
  induction k generalizing i with
  | zero => simp [total]
  | succ k ih =>
    rw [total,total];exact Int.add_le_add (invoice f i) (ih _)

theorem bounded (f : Field r d M n a u g) (hd : d=t*(3*r-1)) :
    2*M*((3*r-1)*(r*t*n-total a 0 n)) ≤ total (ceiling u g) 0 n := by
  rw [←cycle f hd]
  exact chargeSum f _ _
end E612.Briar
