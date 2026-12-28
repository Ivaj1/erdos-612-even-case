import StrictBlocks
/-! Reserve one half of every unselected low capacity. No rounding is
performed: we measure the transport in units of one half. -/
namespace E612.Discharge
open HalfCore
open scoped Classical
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
variable {r d : Int} {H L A X : Seq} {k i n : Nat}

noncomputable def req (H L : Seq) (i : Nat) := if peak H L i then (0:Int) else 2*H i
noncomputable def avail (k : Nat) (H L : Seq) (i : Nat) :=
  if taken k H L i then (0:Int) else 2*L i-1

theorem guardL (u : Exact r d H L A X k) (h : i+3≤k) (p : peak H L i) :
    H (i+1)+H (i+2)<L (i+2) := by
  have := first u h
  have := u.lo i (by omega)
  have := u.hi (i+1) (by omega)
  unfold peak at p
  omega

theorem guardR (u : Exact r d H L A X k) (h : i+3≤k) (p : peak H L (i+2)) :
    H i+H (i+1)<L (i+1) := by
  have := last u h
  have := u.lo (i+3) (by omega)
  have := u.hi (i+1) (by omega)
  unfold peak at p
  simp only [Nat.add_assoc,Nat.reduceAdd] at p
  omega

theorem separated (u : Exact r d H L A X k) (h : i+3≤k) (p : peak H L i) :
    ¬peak H L (i+2) := by
  have := guardL u h p
  have := u.lo (i+3) h
  have := u.hi (i+1) (by omega)
  unfold peak
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem avail_nn (u : Exact r d H L A X k) (len : i≤k) : 0≤avail k H L i := by
  have := u.lo i len
  unfold avail
  split <;> omega

theorem single (u : Exact r d H L A X k) (len : i+1≤k) (m : ¬peak H L i) :
    req H L i ≤ avail k H L i + avail k H L (i+1) := by
  have p := u.lo i (by omega)
  have q := u.lo (i+1) len
  rw [show req H L i=2*H i from ite_eq_right m]
  by_cases l : taken k H L i
  · rw [show avail k H L i=0 from ite_eq_left l]
    rcases l with ⟨l,pk⟩|l
    · have e := (guardFront u.toChain (i:=i-1) (by omega) pk).2
      rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at e
      have f : ¬taken k H L (i+1) := by
        rintro (⟨_,v⟩|⟨v,z⟩)
        · exact m (by simpa using v)
        · have w := separated u (i:=i-1) (by omega) pk
          rw [show i-1+2=i+1 by omega] at w
          exact w z
      rw [show avail k H L (i+1)=2*L (i+1)-1 from ite_eq_right f]
      omega
    exact (m l.2).elim
  rw [show avail k H L i=2*L i-1 from ite_eq_right l]
  by_cases v : taken k H L (i+1)
  · have := avail_nn u len
    rcases v with ⟨_,z⟩|⟨v,z⟩
    · exact (m (by simpa using z)).elim
    have := (guardRear u.toChain (i:=i) (by omega) z).2
    omega
  rw [show avail k H L (i+1)=2*L (i+1)-1 from ite_eq_right v]
  unfold peak at m
  omega

theorem between (a : ¬peak H L i) (b : ¬peak H L (i+1)) :
    avail k H L (i+1) = 2*L (i+1)-1 := by
  unfold avail taken
  rw [Nat.add_sub_cancel]
  exact ite_eq_right (by grind)

theorem leak (u : Exact r d H L A X k) (len : i+2≤k)
    (a : ¬peak H L i) (b : ¬peak H L (i+1)) (l : taken k H L i) :
    req H L i + req H L (i+1) ≤ avail k H L (i+1) := by
  rw [between a b,show req H L i=2*H i from ite_eq_right a,
    show req H L (i+1)=2*H (i+1) from ite_eq_right b]
  rcases l with ⟨l,pk⟩|l
  · have g := guardL u (i:=i-1) (by omega) pk
    rw [show i-1+1=i by omega,show i-1+2=i+1 by omega] at g
    omega
  exact (a l.2).elim

theorem twoCut (u : Exact r d H L A X k) (len : i+2≤k)
    (a : ¬peak H L i) (b : ¬peak H L (i+1)) :
    req H L i + req H L (i+1) ≤ avail k H L i+avail k H L (i+1)+avail k H L (i+2) := by
  have := avail_nn u (i:=i) (by omega)
  have := avail_nn u len
  by_cases l : taken k H L i
  · have := leak u len a b l; omega
  rw [between a b,show req H L i=2*H i from ite_eq_right a,
    show req H L (i+1)=2*H (i+1) from ite_eq_right b,
    show avail k H L i=2*L i-1 from ite_eq_right l]
  by_cases z : taken k H L (i+2)
  · rcases z with ⟨_,g⟩|⟨v,pk⟩
    · rw [show i+2-1=i+1 by omega] at g; exact (b g).elim
    · have := guardR u (i:=i) (by omega) pk; have := u.lo i (by omega); omega
  rw [show avail k H L (i+2)=2*L (i+2)-1 from ite_eq_right z]
  have t := two u len
  simp only [gain,Nat.add_assoc,Nat.reduceAdd] at t
  omega

def Short (D R : Seq) (i : Nat) :=
  D i+D (i+1)≤R i+R (i+1) ∨
  D i+D (i+1)+D (i+2)≤R i+R (i+1)+R (i+2)

theorem short (u : Exact r d H L A X k) (len : i+3≤k)
    (a : ¬peak H L i) (b : ¬peak H L (i+1)) (c : ¬peak H L (i+2)) :
    Short (req H L) (avail k H L) i := by
  by_cases l : taken k H L i
  · have := leak u (i:=i) (by omega) a b l
    have := avail_nn u (i:=i) (by omega)
    unfold Short
    omega
  have e := between (k:=k) b c
  change avail k H L (i+2)=2*L (i+2)-1 at e
  unfold Short
  rw [between a b,e,show avail k H L i=2*L i-1 from ite_eq_right l,
    show req H L i=2*H i from ite_eq_right a,
    show req H L (i+1)=2*H (i+1) from ite_eq_right b,
    show req H L (i+2)=2*H (i+2) from ite_eq_right c]
  have := first u len
  have := u.lo i (by omega)
  omega

theorem halves (u : Exact r d H L A X k) (len : i+n≤k) :
    gain (req H L) (avail k H L) i n ≤ 0 := by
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
      rw [eq',HalfCore.split,eq,show req H L j=0 from ite_eq_left e]
      omega
    have none (j) (a : i≤j) (b : j<i+n) : ¬peak H L j := fun z => h ⟨j,a,b,z⟩
    match n with
    | 0 => have := avail_nn u (i:=i) len; rw [gain]; omega
    | 1 =>
      have := single u len (none i (by omega) (by omega))
      rw [gain,gain]
      omega
    | 2 =>
      have := twoCut u len (none i (by omega) (by omega)) (none (i+1) (by omega) (by omega))
      simp only [gain,Nat.add_assoc,Nat.reduceAdd]
      omega
    | n+3 =>
      have v := short u (i:=i) (by omega) (none i (by omega) (by omega))
        (none (i+1) (by omega) (by omega)) (none (i+2) (by omega) (by omega))
      rcases v with a|a
      · have := ih (n+1) (by omega) (i:=i+2) (by omega)
        rw [gain,gain,show i+1+1=i+2 by omega]
        omega
      · have := ih n (by omega) (i:=i+3) (by omega)
        rw [gain,gain,gain,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega]
        omega

theorem supply (u : Exact r d H L A X k) (len : i≤k) :
    carry (req H L) (avail k H L) i ≤ avail k H L i := by
  obtain ⟨j,n,e,v⟩ := tight (req H L) (avail k H L) i
  have := halves u (i:=j) (n:=n) (by omega)
  omega
end E612.Discharge
