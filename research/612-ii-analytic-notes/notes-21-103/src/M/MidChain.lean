import MidPath
import SweepBody
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


open Seams Spine Ledger Spacing Loop
variable {a u : Ledger.Seq} {i j' n' k' : Nat} {P F : Price} {g : Charge} {K : Int}

theorem physical (s : Step r L x y z R p q w) : Jump r L x y z R p q w := by
  refine ⟨⟨s.hr,s.hL,s.hx,s.hy,s.hz,s.hR,s.hp,s.hq,s.hw,?_,s.left,s.right,
    s.first,s.last,Or.inr (Or.inr ⟨rfl,s.start.1⟩),Or.inr (Or.inr ⟨rfl,s.finish.1⟩)⟩,
    s.start,s.finish⟩
  have := s.triple; omega

theorem telescope (l : small r K P) (v : lips r K P)
    (d : Word r a u) (t : chain r a i k') :
    P (a (i+3*k'+1)) (a (i+3*k'))-P (a (i+1)) (a i)≤K*rent u i (3*k') := by
  induction k' generalizing i with
  | zero => simp [rent,HalfCore.total]
  | succ k' ih =>
    obtain ⟨e,f,b⟩ := peel t
    have m := allSteps l v (physical (cut d e f))
    have h := ih b
    rw [show 3*(k'+1)=3+3*k' by omega,splice,three,←Nat.add_assoc]
    rw [show i+3+1=i+4 by omega] at h
    grind

def bank (r K : Int) (P : Price) : Prop :=
  ∀ {A B}, 1≤A → 1≤B → full r A B →
    denom r*P A B≤K*arm r A B ∧ -denom r*P A B≤K*arm r B A

theorem settle (hk : 0<K) (b : bank r K P) (l : small r K P) (v : lips r K P)
    (d : Word r a u) (t : chain r a i k') : 0≤Sweep.paid r a u i k' := by
  have hr := d.hr
  have h := Int.mul_le_mul_of_nonneg_left (telescope l v d t)
    (show 0≤denom r by unfold denom;omega)
  have f : Ledger.mark r a i := by simpa using t 0 (by omega)
  have g := t k' (by omega)
  have b0 := (b (d.ha (i+1)) (d.ha i) f).1
  have b1 := (b (d.ha (i+3*k'+1)) (d.ha (i+3*k')) g).2
  apply Int.le_of_mul_le_mul_left (a:=K) _ hk
  unfold Sweep.paid leftArm rightArm
  grind

theorem criterion (hk : 0<K) (b : bank r K P) (l : small r K P) (v : lips r K P)
    (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n' a) (pu : HalfCore.per n' u) :
    9*r*n'≤HalfCore.total a 0 n' := by
  by_cases h : HalfCore.total a 0 n'<9*r*n'
  · obtain ⟨s⟩ := Spine.scaleExists hr
    obtain ⟨i,f,m,z,t⟩ := Spine.fromChecks s hr ha hu tr cc pa pu h
    have d := Balance.fromPhysical hr ha hu tr cc
    exact False.elim (Int.not_lt.mpr (settle hk b l v d t.route.middle) (Sweep.negative d t))
  omega

theorem byMidpoint (hk : 0<K) (b : bank r K (price F)) (c : sound F g) (l : budget r K g)
    (v : lips r K (price F))
    (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n' a) (pu : HalfCore.per n' u) :
    9*r*n'≤HalfCore.total a 0 n' :=
  criterion hk b (through c l) v hr ha hu tr cc pa pu
end E612.Mid
