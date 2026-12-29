import QuayGate
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem tagPos (k : Int) (g : 2≤k) : 0≤Reef.tag (200*k) (2560*k) (160*k) := by
  have b : Beam.reserve (200*k) (2560*k) (160*k)≤200*(k:Rat) := by
    have :=Rat.intCast_le_intCast.mpr g
    have a : Bridge.stock (200*k) (2560*k) (160*k)=0 := by unfold Bridge.stock;rw [ite_eq_right (by omega)]
    unfold Beam.reserve Beam.pledge
    rw [a];simp only [Rat.max_def,Rat.min_def];grind
  have e : -Reef.need (200*k) (2560*k) (160*k)≤Reef.need (200*k) (2560*k) (160*k) := by
    apply Rat.le_of_mul_le_mul_left _ (Reef.positive (r:=200*k) (by omega))
    have :=Reef.form (r:=200*k) (by omega) (2560*k) (160*k)
    have :=Rat.intCast_le_intCast.mpr g
    grind
  have :=Rat.floor_monotone e;unfold Reef.tag Reef.twice;omega

def tested (r x L b : Int) := outer r x L b ∨ upper r x L b ∨ ten r x L b ∨
    eight r x L b ∨ Cove.target r x L b ∨ Cove.ten r x L b ∨ middle r x L b

theorem gap (k : Int) (g : 2≤k) :
    let b:=152*k-Reef.tag (200*k) (2560*k) (160*k)
    ¬tested (200*k) (1401*k) (122*k) b ∧ ¬Sound.shielded (200*k) (1401*k) (122*k) b := by
  have :=tagPos k g
  dsimp only
  constructor
  · unfold tested outer upper ten eight middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap coin cut;omega
  unfold Sound.shielded Sound.region ticket fence Sea.wall ticket3 Sea.middle Sea.wide;omega

theorem payTest (t : tested r x L b) : funded r x L b := by
  rcases t with h|h|h|h|h|h|h
  · exact cover h
  · exact upperPay h
  · exact tenPay h
  · exact eightPay h
  · exact Cove.cover h
  · exact Cove.tenPay h
  exact middlePay h

open Reef HalfCore Harbor
def escape (r : Int) : Prop :=
    ∃ A B X Y h N y z R p q w, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    ¬tested r X Y (2*h-tag r A B) ∧ ¬funded r X Y (2*h-tag r A B)

theorem coverAll (h : ¬escape r) : everyPeak r := by
  intro A B i j k X Y a N y z R p q w t u v
  apply Or.inr;apply Or.inr
  by_cases b : tested r X Y (2*a-tag r A B)
  · exact payTest b
  by_cases g : funded r X Y (2*a-tag r A B)
  · exact g
  exact False.elim (h ⟨_,_,_,_,_,_,_,_,_,_,_,_,i,j,k,t,u,v,b,g⟩)

variable {n : Nat} {a u : Harbor.Seq}

theorem residual (hr : 26≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) : escape r := by
  by_cases f : escape r
  · exact f
  have :=assembly hr pos pa pu ha hu tr cc (coverAll f)
  omega
end E612.Quay
