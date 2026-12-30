import AlderCross
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


noncomputable def limb (r A B : Int) := min (gross r A B) (37500000*roof r A B)
noncomputable def price (r A B : Int) :=
  if B≤A then limb r A B else -limb r B A

theorem nonneg (hr : 250≤r) (u : B≤A) : 0≤limb r A B := by
  have k:=Int.mul_nonneg (show 0≤r-4 by omega) (show 0≤shell r A B by unfold shell;omega)
  have :=Int.mul_nonneg (show 0≤11*(3*r-1) by omega) (gain0 r (alt r A B) (width A B))
  unfold limb gross roof Q;unfold width at *;omega

theorem plus (u : B≤A) : price r A B=limb r A B := by unfold price;rw [ite_eq_left u]
theorem flip (hr : 250≤r) (A B : Int) : price r A B = -price r B A := by
  by_cases v : A=B
  · subst B
    have m : Q r A A=0 := by
      have :=gain0 r (alt r A A) (width A A)
      have :=gainMax r (alt r A A) (show 0≤width A A by unfold width;omega)
      unfold Q;unfold width at *;omega
    rw [plus (by omega)]
    have :=nonneg hr (show A≤A by omega)
    unfold limb gross at *;rw [m,Int.mul_zero] at *;unfold width at *;omega
  unfold price;split <;> split <;>omega

theorem settle (hr : 250≤r) (g : Gate r L x y z R p q w)
    (e : C-B≤450000000*bill p q w) :
    (495000*width R z+11*(3*r-1)*C)-(495000*width x L+11*(3*r-1)*B)
      ≤14850000000*Harbor.cost 8 r p q w := by
  have m:=Int.mul_le_mul_of_nonneg_left e (show 0≤11*(3*r-1) by omega)
  have k:=shift g
  unfold speed bill Harbor.cost at *;grind

theorem same (hr : 250≤r) (sc : Scalar r) (g : Gate r L x y z R p q w)
    (u : L≤x) (v : z≤R) :
    price r R z-price r x L≤14850000000*Harbor.cost 8 r p q w := by
  rw [plus v,plus u];unfold limb
  have j : gross r R z-gross r x L≤14850000000*Harbor.cost 8 r p q w :=
    settle hr g (forward hr g u v)
  by_cases d : p+q+w≤24
  · have :=openCap hr sc g d u;omega
  have :=slide g (by omega);omega

theorem switch (hr : 250≤r) (sc : Scalar r) (g : Gate r L x y z R p q w)
    (u : L≤x) (v : R≤z) :
    price r R z-price r x L≤14850000000*Harbor.cost 8 r p q w := by
  rw [flip hr R z,plus v,plus u]
  by_cases e : p+q+w≤24
  · have a:=openCap hr sc g e u
    have b:=openCap hr sc g.rev (by omega) v
    have t:=settle hr g (cross hr g u v)
    unfold limb;rw [show min (gross r x L) (37500000*roof r x L)=gross r x L by omega,show min (gross r z R) (37500000*roof r z R)=gross r z R by omega]
    unfold gross width at *;grind
  have :=nonneg hr u;have :=nonneg hr v
  have :=g.hp;have :=g.hw
  have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤p+q+w-25 by omega)
  unfold Harbor.cost;grind

theorem returnUp (hr : 250≤r) (g : Gate r L x y z R p q w)
    (u : x≤L) (v : z≤R) :
    price r R z-price r x L≤14850000000*Harbor.cost 8 r p q w := by
  rw [flip hr x L,plus v,plus u]
  have a:=gainMax r (alt r L x) (show 0≤width L x by unfold width;omega)
  have b:=gainMax r (alt r R z) (show 0≤width R z by unfold width;omega)
  have d:=shift g
  have f:=reverseLow g (by unfold width speed at *;omega)
  have t:=settle hr g (B:=-Q r L x) (C:=Q r R z) (by unfold Q;unfold width speed bill at *;omega)
  have k : gross r R z+gross r L x≤14850000000*Harbor.cost 8 r p q w := by
    unfold gross width at *;grind
  unfold limb;omega

theorem transfer (hr : 250≤r) (sc : Scalar r) (g : Gate r L x y z R p q w) :
    price r R z-price r x L≤14850000000*Harbor.cost 8 r p q w := by
  by_cases u : L≤x
  · by_cases v : z≤R
    · exact same hr sc g u v
    exact switch hr sc g u (by omega)
  by_cases v : z≤R
  · exact returnUp hr g (by omega) v
  have :=same hr sc g.rev (by omega) (by omega)
  rw [flip hr x L,flip hr R z];unfold Harbor.cost at *;grind

end E612.Alder
