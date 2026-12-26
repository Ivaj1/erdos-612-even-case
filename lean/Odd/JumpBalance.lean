import Odd.PortInterval

/-! Mixed walks can exclude an arbitrary common base price plus
an arbitrary rank slope for each ordered pair of excesses. -/
namespace E612.Odd.Jump.Balance
open Port
set_option maxHeartbeats 2400000
abbrev Slopes := ℕ → ℕ → ℝ
abbrev Key := ℕ × ℕ
abbrev Ledger := List (Key × ℤ)

def priced (P : Rate) (B : Slopes) (r : ℕ) : Rate :=
  fun a b => P a b + r*B a.2 b.2

def Family (L H t : ℕ) := ∃ P B, ∀ r, L≤r → r≤H → Port.Good H r t (priced P B r)

def bill (B : Slopes) (k : Key) := B k.1 k.2 - B k.2 k.1
def total (B : Slopes) : Ledger → ℝ
  | [] => 0
  | (k,v)::l => v*bill B k + total B l

def add (k : Key) (n : ℤ) : Ledger → Ledger
  | [] => [(k,n)]
  | (j,v)::l => if k=j then (j,n+v)::l else (j,v)::add k n l

theorem added (B : Slopes) (k : Key) (n : ℤ) (l : Ledger) :
    total B (add k n l) = n*bill B k + total B l := by
  induction l with
  | nil => simp [add,total]
  | cons j l ih =>
    rcases j with ⟨j,v⟩
    rw [add]
    split
    · next e => subst j;simp [total,add_mul,add_assoc]
    · rw [total,ih,total];ring

def post (a b : Letter) (n : ℤ) (l : Ledger) : Ledger :=
  if a.2=b.2 then l else if a.2<b.2 then add (a.2,b.2) n l else add (b.2,a.2) (-n) l

theorem posted (B : Slopes) (a b : Letter) (n : ℤ) (l : Ledger) :
    total B (post a b n l) = n*(B a.2 b.2-B b.2 a.2) + total B l := by
  unfold post
  split
  · next e => simp [e]
  split <;> rw [added] <;> simp only [bill,Int.cast_neg];ring

def tally : Letter → Letter → List Port.Step → Ledger
  | _,_,[] => []
  | a,b,(r,c)::l => post a b r (post b c (-(r:ℤ)) (tally b c l))

def balanced (L H t : ℕ) (a : Letter) (l : List Port.Step) :=
  obstruction L H t a l && (tally a a l).all (fun v => decide (v.2=0))

theorem zeroed (B : Slopes) {l : Ledger} (h : ∀ e ∈ l, e.2=0) : total B l=0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨j,n⟩ := v
    rw [total,ih (fun e k => h e (by simp [k])),show n=0 from h (j,n) (by simp)]
    simp

variable {L H t : ℕ}
theorem accumulate {P : Rate} {B : Slopes}
    (h : ∀ r, L≤r → r≤H → Port.Good H r t (priced P B r))
    (a b : Letter) (l : List Port.Step) (ok : walk L H t a b l = true) :
    P a b + 2*(↑(H*t*l.length) : ℝ) + total B (tally a b l) ≤ P b a + 2*(mass b l : ℝ) := by
  induction l generalizing a b with
  | nil =>
    rw [walk,decide_eq_true_eq] at ok
    simp [ok,tally,total,mass]
  | cons v l ih =>
    obtain ⟨r,c⟩ := v
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lo,hi,s,u⟩ := Port.check ok.1
    have go := h r lo hi _ _ _ s
    have back := h r lo hi _ _ _ u
    unfold Port.Pays priced at go back
    have step := ih b c ok.2
    rw [mass,List.length_cons,Nat.mul_succ,tally,posted,posted]
    simp only [Nat.cast_add,Int.cast_neg,Int.cast_natCast]
    linarith only [go,back,step]

theorem exclude {a : Letter} {l : List Port.Step} (test : balanced L H t a l=true) :
    ¬Family L H t := by
  rintro ⟨P,B,h⟩
  simp only [balanced,obstruction,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  have u := accumulate h a a l test.1.1
  rw [zeroed B test.2] at u
  have neg : (mass a l : ℝ)<↑(H*t*l.length) := by exact_mod_cast test.1.2
  linarith only [u,neg]

theorem shrink {J K : ℕ} (lo : L≤J) (hi : K≤H) (s : Family L H t) : Family J K t := by
  obtain ⟨P,B,f⟩ := s
  let j := (H-K)*t
  refine ⟨fun a b => P (Port.translate j a) (Port.translate j b),B,?_⟩
  rintro r l u a b c ⟨_,x,y,z,e⟩
  have bal : (H-r)*t = (K-r)*t+j := by unfold j;rw [← Nat.add_mul];congr 1;omega
  have tr : Port.Active H r t (Port.translate j a) (Port.translate j b) (Port.translate j c) := by
    unfold Port.Active
    simp only [Port.translate,bal,Nat.add_sub_add_right]
    exact ⟨u.trans hi,by omega,by omega,by omega,e⟩
  have yes := f r (lo.trans l) (u.trans hi) _ _ _ tr
  have eq : H*t = K*t+j := by unfold j;rw [← Nat.add_mul,Nat.add_sub_of_le hi]
  simp only [Port.Pays,priced,Port.translate] at yes ⊢
  rw [eq] at yes
  simp only [Nat.cast_add] at yes ⊢
  linarith only [yes]

end E612.Odd.Jump.Balance
