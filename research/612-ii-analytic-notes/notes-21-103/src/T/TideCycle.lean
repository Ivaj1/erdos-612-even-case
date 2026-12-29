import TideRise
import HalfCore
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

variable {a u : Harbor.Seq} {n : Nat}

theorem bridge (hr : 16≤r) (A B : Int) :
    (reserve r A B:Rat)≤18000*Water.top 9 r A B := by
  have a : 0≤(r:Rat)-1 := by have := Rat.intCast_le_intCast.mpr hr;grind
  have b : ((max 0 (H r A B):Int):Rat)≤10*max 0 (Water.level 9 r A B) := by
    have c := (Harbor.scaling hr).1
    unfold Water.level
    by_cases j : 0≤H r A B
    · rw [Int.max_eq_right j]
      unfold H; simp only [Rat.max_def];grind
    rw [Int.max_eq_left (by omega)];simp only [Rat.max_def];grind
  have := Rat.mul_le_mul_of_nonneg_left b a
  unfold reserve Water.top Water.supply
  simp only [Rat.max_def];grind

def Allowed (r p q w : Int) := p+q+w≤27 ∨ pass r p q w

def Focus (r : Int) (a u : Harbor.Seq) :=
  ∀ i, Harbor.mark 9 r a i → Harbor.mark 9 r a (i+3) →
    Allowed r (u (i+1)) (u (i+2)) (u (i+3))

theorem covered (hr : 16≤r) (s : Harbor.Word 9 r a u) (all : Focus r a u) :
    Water.Valid 9 r a u (fun A B => -(tent r A B:Rat)/18000) := by
  constructor
  · intro A B ha hb l
    have sy : reserve r A B=reserve r B A := by unfold reserve H;rw [Int.add_comm A B]
    have b1 := bridge hr A B;have b2 := bridge hr B A
    dsimp only [tent]
    split
    · have v := arms hr (show B≤A by omega)
      have := Rat.intCast_le_intCast.mpr v.1
      have := Rat.intCast_le_intCast.mpr v.2.1
      grind
    have v := arms hr (show A≤B by omega)
    have := Rat.intCast_le_intCast.mpr v.1
    have := Rat.intCast_le_intCast.mpr v.2.1
    grind
  intro i l f
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  have v := payment (r:=r) (L:=a i) (x:=a (i+1)) (y:=a (i+2)) (z:=a (i+3))
    (R:=a (i+4)) (p:=u (i+1)) (q:=u (i+2)) (w:=u (i+3))
    ⟨hr,s.ha i,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,
       by omega,by omega,j,by grind,l,f⟩ (all i l f)
  have := Rat.intCast_le_intCast.mpr v
  unfold cost Harbor.cost at *
  grind

theorem mean (hr : 16≤r) (s : Harbor.Word 9 r a u) (d : Cycle.Period n a) (c : Cycle.Period n u) (all : Focus r a u) :
    (n:Rat)*9*r≤Cycle.sum n (Harbor.widths a) :=
  Water.fromNew s (covered hr s all) d c

open HalfCore


theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (all : Focus r a u) : r*9*n≤total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) hr a0 pa pu all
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

end E612.Tide
