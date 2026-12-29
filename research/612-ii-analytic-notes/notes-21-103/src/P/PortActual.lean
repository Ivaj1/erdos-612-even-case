import PortGlobal
namespace E612.Port
open Sea Hill Bank Bridge Lake Beam Reef
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem firstPart (k L : Int) (g : 2≤k) (a : 420*k+1≤L) (b : L≤824*k-1) :
    Window (1000*k) L (12*L+3200*k) (23800*k+5-13*L) (L-1) (12*L+3200*k-12) 14 13 1 := by
  refine ⟨?_,⟨(12*L+3200*k+13)/14,?_⟩,⟨(23800*k+17)/13-L,?_⟩,⟨L-1,?_⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  · omega

theorem run (k : Int) (g : 2≤k) (i : Nat) (d : i≤404*k-1) :
    Below (1000*k) (12*(420*k+i)+3200*k) (420*k+i)
      (7005*k) (610*k) i 0 i := by
  induction i with
  | zero =>
    have f:=Quay.neutralRun (5*k) (by omega) (95*k).toNat (by omega)
    rw [show 200*(5*k)=1000*k by omega, show 1401*(5*k)=7005*k by omega,show 122*(5*k)=610*k by omega] at f
    rw [show 7005*k+13*((95*k).toNat:Int)=12*(420*k+((0:Nat):Int))+3200*k by omega,
        show 610*k-2*((95*k).toNat:Int)=420*k+((0:Nat):Int) by omega] at f
    exact f
  | succ i ih =>
    have u:=ih (by omega)
    have f:=firstPart k (420*k+(i.succ:Int)) g (by omega) (by omega)
    rw [show 420*k+(i.succ:Int)-1=420*k+i by omega,
        show 12*(420*k+(i.succ:Int))+3200*k-12=12*(420*k+i)+3200*k by omega] at f
    refine shiftRoad (Below.move (by omega) (by omega : 0≤(i.succ:Int)) f
      (shiftRoad u (by omega : (i:Int)=(i.succ:Int)-(14+13+1-27)) rfl rfl)) rfl (by omega) (by omega)


theorem corner (k : Int) (g : 2≤k) :
    Below (1000*k) (13088*k-12) (824*k-1) (7005*k) (610*k) (404*k-1) 0 (404*k-1) ∧
    Window (1000*k) (610*k) (7005*k) (19385*k+1) (610*k+5) (7005*k-14) 10 15 1 := by
  have b:=run k g (404*k-1).toNat (by omega)
  rw [show 12*(420*k+((404*k-1).toNat:Int))+3200*k=13088*k-12 by omega,
      show 420*k+((404*k-1).toNat:Int)=824*k-1 by omega] at b
  refine ⟨shiftRoad b (by omega) (by omega) rfl,?_⟩
  apply Tide.useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega

theorem internal (k : Int) (g : 2≤k) : 0≤Reef.tag (1000*k) (13088*k-12) (824*k-1) := by
  have b : Beam.reserve (1000*k) (13088*k-12) (824*k-1)≤1000*(k:Rat) := by
    have :=Rat.intCast_le_intCast.mpr g
    have a : Beam.reach (1000*k) (13088*k-12) (824*k-1)=0 := by unfold Beam.reach;omega
    unfold Beam.reserve Beam.room Beam.pledge
    rw [a];simp only [Rat.max_def,Rat.min_def];grind
  have e : -Reef.need (1000*k) (13088*k-12) (824*k-1)≤Reef.need (1000*k) (13088*k-12) (824*k-1) := by
    apply Rat.le_of_mul_le_mul_left _ (Reef.positive (r:=1000*k) (by omega))
    have :=Reef.form (r:=1000*k) (by omega) (13088*k-12) (824*k-1)
    have :=Rat.intCast_le_intCast.mpr g
    grind
  have :=Rat.floor_monotone e;unfold Reef.tag Reef.twice;omega

theorem gap (k : Int) (g : 2≤k) :
    let b:=2*(404*k-1)-Reef.tag (1000*k) (13088*k-12) (824*k-1)
    ¬Quay.tested (1000*k) (7005*k) (610*k) b ∧ ¬Sound.shielded (1000*k) (7005*k) (610*k) b := by
  have :=internal k g
  dsimp only
  constructor
  · unfold Quay.tested Quay.outer Quay.upper Quay.ten Quay.eight Quay.middle Cove.target Cove.ten Cove.door
    unfold Cove.live Cove.score Cove.firstCap Cove.nextCap Quay.coin Quay.cut;omega
  unfold Sound.shielded Sound.region Sea.ticket fence Sea.wall ticket3 Sea.middle Sea.wide;omega
end E612.Port
