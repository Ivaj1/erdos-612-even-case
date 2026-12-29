import MoorMix
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
open Flint Hill Bank Spire
open Cliff (Ht Loc Duty Face Aux facesFit)

def Zone (r b u x L : Int) := Floor (2945*u*r) b (Loc u x L) (Ht r u x L)
theorem realize (j : suit p q w) (c : Cut r b x y)
    (s : Face r x y p q w ∧ Aux r x y p q w) : Fit r b x y p q w :=
  ⟨c,j.1,j.2.1,j.2.2.1,j.2.2.2.1,j.2.2.2.2.1,j.2.2.2.2.2.1,s.1.1,s.2.1,
     fun h => ⟨s.1.2 h,s.2.2 h⟩⟩


theorem flat (hr : 10000≤r) (g : 1≤u) (c : Shift (2945*u*r) b) (s : Zone r b u x L)
    (d0 : Flint.band r x L) : adjust r x L=0 := by
  by_cases a : 0<adjust r x L
  · have :=Int.mul_le_mul_of_nonneg_left (lip a) (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left d0.2 (show 0≤u by omega)
    unfold Zone Floor Ht at s;unfold Shift at c
    grind
  unfold adjust at *;omega

theorem level (s : adjust r x L=0) :
    Ht r u x L=2*Loc u x L+15*(1000*(2945*u)*L) := by
  unfold Ht Loc phi;rw [s];grind

theorem valid (hr : 10000≤r) (g : 1≤u) (c : Shift (2945*u*r) b)
    (s : Zone r b u x L) (d0 : Flint.band r x L) (j : suit p q w)
    (a : Flint.side r x L p q w) (e : Flint.side r L x w q p) (h : 1≤L) :
    Fit (2945*u*r) b (Loc u x L) (1000*(2945*u)*L) p q w := by
  unfold Zone at s
  rw [level (flat hr g c s d0)] at s
  have f:=facesFit j a e (by omega) (show 0≤2945*u by omega)
  rw [show 1000*(2945*u)*(x-L)=Loc u x L by unfold Loc;grind] at f
  exact realize j ⟨c,s,Int.mul_nonneg (by omega) (by omega)⟩ f

theorem move (hr : 10000≤r) (g : 1≤u) (c : Shift (2945*u*r) b)
    (i : Flint.band r x L) (j : Flint.band r R z) (v : Window r L x y z R p q w)
    (a : Zone r b u x L) (e : Zone r b u R z) :
    Carry (2945*u*r) b (Loc u x L) (Ht r u x L) (Loc u R z) (Ht r u R z)
      (Duty u (p+q+w-27)) := by
  have h:=v.left; have k:=v.right
  have t:=congrArg (fun z=>u*z) h
  have w0:=congrArg (fun z=>u*z) k
  by_cases l : 2*q≤p+w
  · obtain ⟨l1,l2⟩:=backwards v.toStep i l
    have :=Int.mul_le_mul_of_nonneg_left l1 (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left l2 (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left l (show 0≤u by omega)
    have z0 : Loc u x L≤Loc u R z := by unfold Loc;grind
    have bounds:=limits c z0
    unfold Carry Duty Ht
    unfold Loc at *
    grind
  have :=Int.mul_le_mul_of_nonneg_left (show p+w≤2*q by omega) (show 0≤u by omega)
  have z0 : Loc u R z≤Loc u x L := by unfold Loc;grind
  by_cases pay : 31≤p+q+w
  · have l2:=(widePay v.toStep i.1 (by unfold larg;omega) (Or.inl (by omega))).2
    have :=Int.mul_le_mul_of_nonneg_left l2 (show 0≤u by omega)
    have :=Int.mul_le_mul_of_nonneg_left pay (show 0≤u by omega)
    have bounds:=limits c z0
    unfold Carry Duty Ht
    unfold Loc at *
    grind
  have m:=short v.toStep (by omega)
  obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩⟩:=facets hr v.toStep
  have T:=valid hr g c a i m a1 b1 v.hL
  have U:=valid hr g c e j m a2 b2 v.hz
  rw [level (flat hr g c a i),level (flat hr g c e j)]
  have y0:=transit T U z0 (show Loc u x L-Loc u R z=1000*2945*u*(2*q-p-w) by
    unfold Loc;grind) (by grind)
  rwa [show Duty u (p+q+w-27)=51000*(1000*2945*u)*(27-p-q-w) by unfold Duty;grind]

end E612.Moor
