import SeaConstruct
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def c1 (ρ ξ η : Rat) := (3*ρ+ξ-14*η)/84
def c2 (ρ ξ η : Rat) := (513*ρ+115*ξ-1694*η)/10080
def c3 (ρ ξ η : Rat) := (33123*ρ+5945*ξ-90874*η)/537600
def c4 (ρ ξ η : Rat) := (653769*ρ+101515*ξ-1595822*η)/9400320

def range (ρ ξ η : Rat) := 0<ρ ∧ 6*ρ≤ξ ∧
  ξ≤6*ρ+2*η ∧ 14*η≤ξ+3*ρ ∧ 2883647*(5*ξ+14*η)≤121863591*ρ

theorem explicitPlan (h : range ρ ξ η) :
    Plan ρ ξ η (c1 ρ ξ η) (c2 ρ ξ η) (c3 ρ ξ η) (c4 ρ ξ η) := by
  unfold range at h
  have a : 84*c1 ρ ξ η=3*ρ+ξ-14*η := by
    have :=Rat.div_mul_cancel (a:=3*ρ+ξ-14*η) (b:=84) (by decide)
    unfold c1;grind
  have b : 10080*c2 ρ ξ η=513*ρ+115*ξ-1694*η := by
    have :=Rat.div_mul_cancel (a:=513*ρ+115*ξ-1694*η) (b:=10080) (by decide)
    unfold c2;grind
  have c : 537600*c3 ρ ξ η=33123*ρ+5945*ξ-90874*η := by
    have :=Rat.div_mul_cancel (a:=33123*ρ+5945*ξ-90874*η) (b:=537600) (by decide)
    unfold c3;grind
  have d : 9400320*c4 ρ ξ η=653769*ρ+101515*ξ-1595822*η := by
    have :=Rat.div_mul_cancel (a:=653769*ρ+101515*ξ-1595822*η) (b:=9400320) (by decide)
    unfold c4;grind
  constructor <;> try simp only [level15,level16,level17,level18]
  all_goals grind

theorem explicitFormula (h : range ρ ξ η) (u : 6*ρ≤α) (v : β≤ρ) :
    Flow ρ ξ η α β κ ↔
      limits ξ η α β κ (c1 ρ ξ η) (c2 ρ ξ η) (c3 ρ ξ η) (c4 ρ ξ η) :=
  formula h.1 u v (explicitPlan h)

theorem family (h : 40≤k) :
    range (level (2*k)) (reduc (14*k+1)) (reduc (k+4)) := by
  have :=Rat.intCast_le_intCast.mpr h
  unfold range level reduc;grind

theorem sample (h : 0<ρ) :
    Plan ρ (7*ρ) (ρ/2) (ρ/28) (157*ρ/3360) (9767*ρ/179200) (188821*ρ/3133440) := by
  have :=Rat.div_mul_cancel (a:=ρ) (b:=2) (by decide)
  have :=Rat.div_mul_cancel (a:=ρ) (b:=28) (by decide)
  have :=Rat.div_mul_cancel (a:=157*ρ) (b:=3360) (by decide)
  have :=Rat.div_mul_cancel (a:=9767*ρ) (b:=179200) (by decide)
  have :=Rat.div_mul_cancel (a:=188821*ρ) (b:=3133440) (by decide)
  constructor <;> try simp only [level15,level16,level17,level18]
  all_goals grind
end E612.Sea
