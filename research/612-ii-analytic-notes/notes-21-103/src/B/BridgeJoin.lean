import BridgePort
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}



def Agreement (r : Int) (a u : Harbor.Seq) (g : Nat → Rat) : Prop := ∀ i,
  (chooseMark r a i → chooseMark r a (i+3) →
    g i - g (i+3) ≤ (cost 9 r (u (i+1)) (u (i+2)) (u (i+3)):Rat)) ∧
  (chooseMark r a i → ¬chooseMark r a (i+3) → rate r*g i ≤ bank r (a i) (a (i+1))) ∧
  (¬chooseMark r a i → chooseMark r a (i+3) → -(rate r*g (i+3)) ≤ bank r (a (i+4)) (a (i+3)))

theorem joinNine (s : Word 9 r a u) (h : Agreement r a u g) :
    Flex (before r a) (after r a) 9 r a u (chooseMark r a) g := by
  intro i
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  refine ⟨(h i).1,?_,?_⟩
  · intro l f
    apply Rat.le_trans ((h i).2.1 l f)
    unfold chooseMark sector at l f
    simp only [Nat.add_assoc,Nat.reduceAdd] at f
    exact offer (L:=a (i+4)) (R:=a i) s.hr (s.ha _) (s.ha _) (s.ha _) (s.ha _) (s.ha _)
      (s.hu (i+2)) (s.hu (i+1)) (s.hu i) (by omega) (by omega) (by omega) (by grind) (by grind)
      (by unfold sector;omega) (by unfold sector;omega)
  intro l f
  apply Rat.le_trans ((h i).2.2 l f)
  exact offer (L:=a i) (R:=a (i+4)) s.hr (s.ha _) (s.ha _) (s.ha _) (s.ha _) (s.ha _)
      (s.hu i) (s.hu (i+1)) (s.hu (i+2)) (by omega) (by omega) (by omega) j (by grind) f l

theorem mean (s : Word 9 r a u) (d : Period n a) (c : Period n u)
    (gp : Period n g) (h : Agreement r a u g) : (n:Rat)*9*r≤sum n (widths a) :=
  paid s gp (joinNine s h) d c

open HalfCore




theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (gp : Period n g) (agreement : Agreement r a u g) : r*9*n≤total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) a0 pa pu gp agreement
  have integral (j m : Nat) : Cycle.sum m (fun i => Harbor.widths a (j+i))=(total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,total]
    | succ m ih =>
      rw [Cycle.succ,ih,join a j m 1]
      simp only [total,Harbor.widths];grind
  have k := integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

end E612.Bridge
