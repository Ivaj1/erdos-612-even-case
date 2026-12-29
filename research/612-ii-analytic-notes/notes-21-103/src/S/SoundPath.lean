import SoundCaps
namespace E612.Sound
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


variable {P Q : Profile}

theorem stretch (h : 0<κ) (m : 80≤r) (g : ξ=12*(r:Rat)+41) (l : (r:Rat)-9≤2*κ)
    (u : Next P Q) : Improve r κ (G ξ κ P) (T κ P) (G ξ κ Q) (T κ Q) := by
  intro p q w i j τ a b c d e x y
  obtain ⟨i0,i1,j0,j1,t0,e0⟩:=units h c d e a b
  have v:=limit a m g l (show 0≤P.G (i/κ)+10*P.T (i/κ) by
    have :=P.g _ i0 i1;have :=P.t _ i0 i1;grind)
    (show link r ξ κ p q w (11*(p:Rat)) 0 (P.G (i/κ)+10*P.T (i/κ)) by
      unfold link;unfold top G T at x;grind)
  have f:=limit a m g l (P.g _ j0 j1)
    (show link r ξ κ p q w ((p:Rat)+10*w) ((q:Rat)-w) (P.G (j/κ)) by
      unfold link;unfold bottom G at y;grind)
  obtain ⟨x1,y1⟩:=u p q w _ _ _ a t0 i0 j1 e0 v f
  have :=Rat.mul_le_mul_of_nonneg_left x1 (Rat.le_of_lt h)
  have :=Rat.mul_le_mul_of_nonneg_left y1 (Rat.le_of_lt h)
  have e1:=Rat.div_mul_cancel (a:=τ) (b:=κ) (by grind)
  have :=congrArg (fun z => drift p q w*z) e1
  have :=congrArg (fun z => slope p q w*z) e1
  unfold G T;grind

inductive Iteration : Profile → Prop where
| base : Iteration empty
| update {P Q : Profile} (t : Iteration P) (f : Next P Q) : Iteration Q

theorem ratioZero (h : 0<κ) : 0/κ=0 := by
  obtain ⟨_,_,e⟩:=portion h (i:=0) (by grind) (by grind)
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) h) (Rat.le_of_mul_le_mul_left (by grind) h)
theorem ratioOne (h : 0<κ) : κ/κ=1 := by
  obtain ⟨_,_,e⟩:=portion h (i:=κ) (by grind) (by grind)
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by grind) h) (Rat.le_of_mul_le_mul_left (by grind) h)

theorem predict (t : Iteration P) (h : 0<κ) (m : 80≤r) (g : ξ=12*(r:Rat)+41)
    (l : (r:Rat)-9≤2*κ) :
    Estimate r ξ η μ 0 κ (G ξ κ P) (T κ P) := by
  induction t with
  | base =>
    intro α β i j a b e
    unfold G T empty
    have :=span a;grind
  | @update P Q t u ih =>
    apply improve ih (stretch h m g l u)
    · unfold G
      rw [ratioZero h,Q.g0];grind
    unfold T
    rw [ratioOne h,Q.t1];grind

theorem terminal (s : Track r ξ η μ 0 κ) (m : 80≤r) (g : ξ=12*(r:Rat)+41)
    (l : (r:Rat)-9≤2*κ) (t : Iteration P) :
    κ*P.T 0≤η := by
  have h : 0<κ := by have :=Rat.intCast_le_intCast.mpr m;grind
  have :=(check s (predict t h m g l)).1
  unfold T at this
  rwa [ratioZero h] at this

def checkpoint := ∃ P : Profile, Iteration P ∧ 1034<71*P.T 0

theorem family (h : 40≤k) (c : checkpoint) :
    funded (2*k) (14*k+1) (k+4) (2*(k-1)-Reef.tag (2*k) (26*k-9) (2*k-1)) := by
  intro C D n N o y z R p q w a u b
  by_cases f : ((2*(k-1)-Reef.tag (2*k) (26*k-9) (2*k-1)-2*n:Int):Rat)<Sea.bill (C-D) (z-R) (p+q+w-27)
  case neg => grind
  exfalso
  obtain ⟨ξ,κ,s,j⟩:=reach a u b f
  obtain ⟨P,t,z0⟩:=c
  have g : W (14*k+1) (k+4)=12*((2*k:Int):Rat)+41 := by unfold W;grind
  have :=Rat.intCast_le_intCast.mpr h
  have :=Rat.intCast_le_intCast.mpr (Reef.tagBound (r:=2*k) (A:=26*k-9) (B:=2*k-1)
    (by omega) (by unfold sector;omega))
  have l : ((2*k:Int):Rat)-9≤2*κ := by grind
  have :=terminal s (by omega) g l t
  have :=Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt z0) (by grind : 0≤κ)
  unfold diff at *
  grind
end E612.Sound
