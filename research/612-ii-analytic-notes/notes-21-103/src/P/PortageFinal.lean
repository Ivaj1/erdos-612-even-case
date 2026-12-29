import PortageUp
import HarborCycle
import HalfCore
namespace E612.Shore
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r A B : Int} {a u : Harbor.Seq} {n : Nat}

theorem bridge (hr : 150≤r) (A B : Int) :
    (reserve r A B:Rat)≤471240000*Harbor.reserve 7 r A B := by
  have b : bank r A B≤23562000*max 0 (21*r-23-2*(A+B)) := by unfold bank;omega
  have := Int.mul_le_mul_of_nonneg_left b (show 0≤r-3 by omega)
  have := Rat.intCast_le_intCast.mpr this
  have hi : 0≤(r:Rat)-3 := by have := Rat.intCast_le_intCast.mpr hr;grind
  have hu : ((max 0 (21*r-23-2*(A+B)):Int):Rat)≤2*max 0 (Harbor.margin 7 r A B) := by
    unfold Harbor.margin Harbor.cut
    by_cases h : 0≤21*r-23-2*(A+B)
    · rw [Int.max_eq_right h];simp only [Rat.max_def];grind
    rw [Int.max_eq_left (by omega)];simp only [Rat.max_def];grind
  have := Rat.mul_le_mul_of_nonneg_left hu hi
  have : 0≤max 0 (Harbor.margin 7 r A B) := by simp only [Rat.max_def];grind
  unfold reserve Harbor.reserve;grind

theorem covered (hr : 150≤r) (s : Harbor.Word 7 r a u) :
    Harbor.Covered 7 r a u (fun A B => -(tent r A B:Rat)/471240000) := by
  constructor
  · intro A B ha hb l
    have sy : reserve r A B=reserve r B A := by unfold reserve bank;rw [Int.add_comm A B]
    have b1 := bridge hr A B;have b2 := bridge hr B A
    dsimp only [tent]
    split
    · have v := arms hr (show B≤A by omega)
      have := Rat.intCast_le_intCast.mpr v.1
      have := Rat.intCast_le_intCast.mpr v.2.2
      grind
    have v := arms hr (show A≤B by omega)
    have := Rat.intCast_le_intCast.mpr v.1
    have := Rat.intCast_le_intCast.mpr v.2.2
    grind
  intro i l f
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  have v := mainStep (r:=r) (L:=a i) (x:=a (i+1)) (y:=a (i+2)) (z:=a (i+3))
    (R:=a (i+4)) (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3))
    ⟨hr,s.ha i,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,
       by omega,by omega,j,by grind,l,f⟩
  have := Rat.intCast_le_intCast.mpr v
  unfold cost Harbor.cost at *
  grind

theorem mean (hr : 150≤r) (s : Harbor.Word 7 r a u) (d : Cycle.Period n a) (c : Cycle.Period n u) :
    (n:Rat)*7*r≤Cycle.sum n (Harbor.widths a) :=
  Harbor.from_price s (covered hr s) d c

open HalfCore


theorem seven (hr : 150≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=7*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*7*n≤total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 7 r a u :=
    ⟨Or.inl rfl,by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) hr a0 pa pu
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

end E612.Shore
