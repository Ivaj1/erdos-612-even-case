import Odd.PortPrice

/-! A path whose two end cuts have equal letters can be tested both
forwards and backwards. The ranks may change at each step. -/
namespace E612.Odd.Port
variable {r H L t d x y z p q w : ℕ} {a b c : Letter}
set_option maxHeartbeats 1500000

theorem flip (f : Frame r d x y z p q w) : Frame r d z y x w q p := by
  obtain ⟨hx,bx,hy,by',hz,bz,hp,hq,hw,eq,hl,bl,hh,bh,c₁,c₂,c₃⟩ := f
  unfold Frame
  dsimp only
  rw [Nat.add_comm z y,Nat.add_comm y x]
  exact ⟨hz,bz,hy,by',hx,bx,hw,hq,hp,by omega,hh,bh,hl,bl,mirror c₃,mirror c₂,mirror c₁⟩

instance : Decidable (Frame r d x y z p q w) := by
  unfold Frame;dsimp only;infer_instance

def valid (L H t r : ℕ) (a b c : Letter) : Prop :=
  let v := (H-r)*t
  2 ≤ r ∧ L ≤ r ∧ r ≤ H ∧ v<a.1 ∧ v<b.1 ∧ v<c.1 ∧
  Frame r (t*(3*r-1)) (a.1-v) (b.1-v) (c.1-v) a.2 b.2 c.2

instance : Decidable (valid L H t r a b c) := by unfold valid;dsimp only;infer_instance

theorem check (h : valid L H t r a b c) :
    L ≤ r ∧ r ≤ H ∧ Active H r t a b c ∧ Active H r t c b a := by
  obtain ⟨hr,lo,hi,x₁,y₁,z₁,f⟩ := h
  exact ⟨lo,hi,⟨hi,x₁,y₁,z₁,realize hr f⟩,hi,z₁,y₁,x₁,realize hr (flip f)⟩

abbrev Step := ℕ × Letter

def walk (L H t : ℕ) : Letter → Letter → List Step → Bool
  | a,b,[] => decide (a=b)
  | a,b,(r,c)::l => decide (valid L H t r a b c) && walk L H t b c l

def mass : Letter → List Step → ℕ
  | _,[] => 0
  | b,(_,c)::l => b.1+mass c l

def obstruction (L H t : ℕ) (a : Letter) (l : List Step) : Bool :=
  walk L H t a a l && decide (mass a l < H*t*l.length)

theorem path {P : Rate} (h : ∀ r, L ≤ r → r ≤ H → Good H r t P)
    (a b : Letter) (l : List Step) (ok : walk L H t a b l = true) :
    P a b + 2*(↑(H*t*l.length) : ℝ) ≤ P b a + 2*(mass b l : ℝ) := by
  induction l generalizing a b with
  | nil =>
    simp only [walk,decide_eq_true_eq] at ok
    simp [ok,mass]
  | cons s l ih =>
    obtain ⟨r,c⟩ := s
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lo,hi,go,rev⟩ := check ok.1
    have left := h r lo hi _ _ _ go
    have right := h r lo hi _ _ _ rev
    unfold Pays at left right
    have tail := ih b c ok.2
    rw [mass,List.length_cons,Nat.mul_succ,Nat.cast_add,Nat.cast_add]
    linarith only [left,right,tail]

theorem excludes {l : List Step} (ok : obstruction L H t a l = true) :
    ¬ Common L H t := by
  rintro ⟨P,h⟩
  rw [obstruction,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hh : (mass a l : ℝ) < ↑(H*t*l.length) := by exact_mod_cast ok.2
  linarith only [path h a a l ok.1,hh]

end E612.Odd.Port
