import Guard
/-! Simultaneous deletion of all dominant triples, including their
signed contributions. The remaining demands satisfy every interval cut. -/
namespace E612.Alternating
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
open scoped Classical
variable {r d : Int} {H L A X : Seq} {k i n : Nat}

noncomputable def demand (H L : Seq) (i : Nat) := if peak H L i then (0:Int) else H i
def taken (k : Nat) (H L : Seq) (i : Nat) :=
  (0<i ∧ peak H L (i-1)) ∨ (i<k ∧ peak H L i)
noncomputable def room (k : Nat) (H L : Seq) (i : Nat) :=
  if taken k H L i then (0:Int) else L i

theorem split (H L : Seq) (i j m : Nat) :
    gain H L i (j+1+m) = gain H L i j + H (i+j) + gain H L (i+j+1) m := by
  induction j generalizing i with
  | zero =>
    rw [show 0+1+m=m+1 by omega,gain,gain]
    simp only [Nat.add_zero]
    omega
  | succ j ih =>
    rw [show j+1+1+m=j+1+m+1 by omega,gain,ih,gain,
      show i+1+j=i+(j+1) by omega]
    omega

theorem exactGain (u : Chain r d H L A X k) (h : i+n≤k)
    (none : ∀ j, i≤j → j<i+n → ¬peak H L j) :
    gain (demand H L) (room k H L) i n =
      gain H L i n + (L i - room k H L i) +
      (if n=0 then 0 else L (i+n)-room k H L (i+n)) := by
  induction n generalizing i with
  | zero => simp [gain]; omega
  | succ n ih =>
    rw [gain,gain, ih (i:=i+1) (by omega) (by intros j s b; exact none j (by omega) (by omega))]
    have dd : demand H L i = H i := ite_eq_right (none i (by omega) (by omega))
    rw [dd, show i+1+n=i+(n+1) by omega]
    cases n with
    | zero => simp; omega
    | succ n =>
      have rr : room k H L (i+1) = L (i+1) := by
        unfold room
        apply ite_eq_right
        unfold taken
        rw [Nat.add_sub_cancel]
        have a := none i (by omega) (by omega)
        have b := none (i+1) (by omega) (by omega)
        grind
      rw [rr]
      simp only [Nat.succ_ne_zero, ite_false]
      omega

theorem simple (u : Chain r d H L A X k) (len : i+n≤k)
    (none : ∀ j, i≤j → j<i+n → ¬peak H L j)
    (left : 0<i → ¬peak H L (i-1)) (right : i+n<k → ¬peak H L (i+n)) :
    gain (demand H L) (room k H L) i n ≤ 0 := by
  have nt (j) (a : i≤j) (b : j≤i+n) : ¬taken k H L j := by
    rintro (⟨p,t⟩|⟨p,t⟩)
    · by_cases e : j=i
      · subst j; exact left p t
      exact none (j-1) (by omega) (by omega) t
    · by_cases e : j=i+n
      · subst j; exact right p t
      exact none j a (by omega) t
  have hi : room k H L i=L i := ite_eq_right (nt i (by omega) (by omega))
  have hi' : room k H L (i+n)=L (i+n) := ite_eq_right (nt (i+n) (by omega) (by omega))
  rw [exactGain u len none, hi,hi']
  have w : gain H L i n≤0 := by
    by_cases e : 0<gain H L i n
    · have a := head u len e
      have b := (residue u len e).1
      have c := none i (by omega) (by omega)
      unfold peak at c
      omega
    omega
  split <;> omega

theorem cuts (u : Chain r d H L A X k) (len : i+n≤k) :
    gain (demand H L) (room k H L) i n ≤ 0 := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases h : ∃ j, i≤j ∧ j<i+n ∧ peak H L j
    · obtain ⟨j,q,w,e⟩ := h
      let a := j-i
      let b := i+n-j-1
      have eq : i+a=j := by unfold a; omega
      have eq' : n=a+1+b := by unfold a b; omega
      have v := ih a (by omega) (i:=i) (by omega)
      have v' := ih b (by omega) (i:=j+1) (by omega)
      rw [eq',split,eq,show demand H L j=0 from ite_eq_left e]
      omega
    have none (j) (a : i≤j) (b : j<i+n) : ¬peak H L j := fun z => h ⟨j,a,b,z⟩
    match n with
    | 0 =>
      have := u.lo i (by omega)
      unfold gain room
      split <;> omega
    | 1 =>
      have m := none i (by omega) (by omega)
      have d0 : demand H L i=H i := ite_eq_right m
      have p := u.lo i (by omega)
      have q := u.lo (i+1) len
      rw [gain,gain,d0]
      have t1 (l : taken k H L i) :
          H i+2≤L (i+1) ∧ ¬taken k H L (i+1) := by
        rcases l with ⟨l,pk⟩|l
        · have e := (guardFront u (i:=i-1) (by omega) pk).2
          have e' := apart2 u (i:=i-1)
          rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at e
          refine ⟨e,?_⟩
          rintro (⟨_,v⟩|⟨v,z⟩)
          · exact m (by simpa using v)
          · have w := e' (by omega) pk
            rw [show i-1+2=i+1 by omega] at w
            exact w z
        · exact (m l.2).elim
      have t2 (v : taken k H L (i+1)) : H i+2≤L i := by
        rcases v with ⟨_,t⟩|⟨l,t⟩
        · exact (m (by simpa using t)).elim
        · exact (guardRear u (i:=i) (by omega) t).2
      unfold peak at m
      unfold room
      split <;> rename_i s
      · obtain ⟨e,f⟩ := t1 s
        rw [ite_eq_right f]
        omega
      split <;> rename_i t
      · have := t2 t; omega
      omega
    | n+2 =>
      by_cases l : 0<i ∧ peak H L (i-1)
      · have g := guardLeft u (i:=i-1) (by omega) l.2
        rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at g
        have v := ih n (by omega) (i:=i+2) (by omega)
        have a := none i (by omega) (by omega)
        have b := none (i+1) (by omega) (by omega)
        have p : ¬taken k H L (i+1) := by unfold taken; rw [Nat.add_sub_cancel]; grind
        have t : taken k H L i := .inl l
        rw [gain,gain,show demand H L i=H i from ite_eq_right a,
          show demand H L (i+1)=H (i+1) from ite_eq_right b,
          show room k H L i=0 from ite_eq_left t, show room k H L (i+1)=L (i+1) from ite_eq_right p,
          show i+1+1=i+2 by omega]
        omega
      by_cases rgt : i+(n+2)<k ∧ peak H L (i+(n+2))
      · have e : peak H L (i+n+2) := by rw [Nat.add_assoc]; exact rgt.2
        have g := guardRight u (i:=i+n) (by omega) e
        have v := ih n (by omega) (i:=i) (by omega)
        have a := none (i+n) (by omega) (by omega)
        have b := none (i+n+1) (by omega) (by omega)
        have p : ¬taken k H L (i+n+1) := by unfold taken; rw [Nat.add_sub_cancel]; grind
        have t : taken k H L (i+n+2) := .inr ⟨by omega,e⟩
        rw [back,back,show i+(n+1)=i+n+1 by omega,show i+n+1+1=i+n+2 by omega,
          show demand H L (i+n)=H (i+n) from ite_eq_right a,
          show demand H L (i+n+1)=H (i+n+1) from ite_eq_right b,
          show room k H L (i+n+2)=0 from ite_eq_left t, show room k H L (i+n+1)=L (i+n+1) from ite_eq_right p]
        omega
      exact simple u len none (fun a b => l ⟨a,b⟩) (fun a b => rgt ⟨a,b⟩)
end E612.Alternating
