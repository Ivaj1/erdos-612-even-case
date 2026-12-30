import AspenIntegral
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


def Fits (r H D C : Int) :=
  C=0 ∨ ∃h:Int,0≤h ∧ h≤180000*r ∧ h≤H ∧ C=area r h D+3000*(h-H)

theorem best (r H D : Int) : ∃C:Int,Fits r H D C ∧ ∀a,Fits r H D a → a≤C := by
  have g : 0≤18000*max 0 D := by omega
  have u : Fits r H D (18000*max 0 D-18000*max 0 D) := .inl (by omega)
  obtain ⟨i,b,v,f⟩:=firstInt (fun j=>Fits r H D (18000*max 0 D-j)) g u
  refine ⟨_,v,?_⟩
  intro a t
  have k : 0≤18000*max 0 D-a := by
    rcases t with rfl|⟨h,_,_,p,q⟩
    · omega
    have :=ranges r h (show 0≤max 0 D by omega)
    rw [show area r h (max 0 D)=area r h D by unfold area;rw [show (max 0 D).toNat=D.toNat by omega]] at this
    omega
  have :=f _ k (by rw [show 18000*max 0 D-(18000*max 0 D-a)=a by omega];exact t)
  omega

noncomputable def gain (r H D : Int) := (best r H D).choose
theorem realized (r H D : Int) : Fits r H D (gain r H D) := (best r H D).choose_spec.1
theorem earned (D : Int) (a : 0≤h) (b : h≤180000*r) (c : h≤H) :
    area r h D+3000*(h-H)≤gain r H D :=
  (best r H D).choose_spec.2 _ (.inr ⟨_,a,b,c,rfl⟩)
theorem gain0 (r H D : Int) : 0≤gain r H D := (best r H D).choose_spec.2 _ (.inl rfl)
theorem gainMax (r H : Int) (a : 0≤D) : gain r H D≤18000*D := by
  rcases realized r H D with e|⟨h,_,_,b,c⟩
  · omega
  have :=ranges r h a;omega

noncomputable def Q (r A B : Int) := gain r (alt r A B) (width A B)
noncomputable def gross (r A B : Int) := 495000*width A B+11*(3*r-1)*Q r A B

theorem openCap (hr : 200≤r) (sc : Scalar r) (s : Gate r L x y z R p q w)
    (p0 : p+q+w≤24) (u : L≤x) :
    gross r x L≤37500000*roof r x L := by
  unfold gross Q
  rcases realized r (alt r x L) (width x L) with e|⟨h,a,b,c,d⟩
  · rw [e,Int.mul_zero,Int.add_zero]
    have :=extent s p0;have :=s.hl
    have f : 33*(r-14)≤shell r x L := by unfold shell;omega
    have :=Int.mul_nonneg (show 0≤r-200 by omega) (show 0≤shell r x L by omega)
    unfold roof width;grind
  exact beneath s hr p0 u (savings hr sc s.hl u a b c d)

end E612.Aspen
