import AspenEnvelope
import AspenTravel
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem across (hr : 200≤r) (g : Gate r L x y z R p q w)
    (e : L≤x) (f : z≤R) (h0 : h≤alt r x L) (h1 : h≤alt r R z) :
    area r h (width R z)-area r h (width x L)≤450000000*bill p q w ∧
    area r h (width R z)-area r h (width x L)≤
      450000000*bill p q w+3000*(alt r R z-alt r x L) := by
  have d:=shift g
  have t:=exactAlt r x L;have s:=exactAlt r R z
  have a:=(limits hr g.hl e).1;have b:=(limits hr g.hz f).1
  by_cases v : 0<speed p q w
  · have u : width R z≤width x L := by omega
    obtain ⟨k,y0⟩:=trip hr g v rfl b u (by omega)
      (fun j l m=>middle hr v d m l h0 h1)
    rw [d] at k y0
    unfold change at y0
    constructor
    · apply Int.le_of_mul_le_mul_left _ v;grind
    have t0:=congrArg (fun i=>speed p q w*i) t
    have t1:=congrArg (fun i=>speed p q w*i) s
    apply Int.le_of_mul_le_mul_left _ v;grind
  have k:=growth r h a (show width x L≤width R z by omega)
  have y0:=reverseLow g (by unfold speed at v;omega)
  have : bend r (width x L)≤bend r (width R z) := by unfold bend;omega
  unfold speed bill at *;omega

theorem forward (hr : 200≤r) (g : Gate r L x y z R p q w)
    (e : L≤x) (f : z≤R) :
    Q r R z-Q r x L≤450000000*bill p q w := by
  have a:=limits hr g.hl e;have b:=limits hr g.hz f
  unfold Q
  have u : (gain r (alt r R z) (width R z)=0 ∧ 0≤bill p q w) ∨
      ∃h,0≤h ∧ h≤180000*r ∧ h≤alt r R z ∧
        gain r (alt r R z) (width R z)≤area r h (width R z)+3000*(h-alt r R z) := by
    rcases realized r (alt r R z) (width R z) with j|⟨h,p,q,w,k⟩
    · by_cases m : 0≤bill p q w
      · exact .inl ⟨j,m⟩
      have y0 : 5*(z+R)≤36*r := (extentLoss g.rev (by unfold bill at m;omega)).2.2
      have c : alt r R z≤180000*r := by
        have :=exactAlt r R z;unfold axis width bend at *;omega
      have :=ranges r (alt r R z) b.1
      exact .inr ⟨_,b.2,c,by omega,by omega⟩
    exact .inr ⟨h,p,q,w,by omega⟩
  rcases u with ⟨k,t⟩|⟨h,l,j,n,w⟩
  · have :=gain0 r (alt r x L) (width x L);omega
  by_cases m : h≤alt r x L
  · have :=(across hr g e f m n).2
    have :=earned (width x L) l j m;omega
  have :=(across hr g e f (show alt r x L≤alt r x L by omega) (by omega)).1
  have :=mono r b.1 (show alt r x L≤h by omega)
  have :=earned (r:=r) (width x L) a.2 (by omega) (show alt r x L≤alt r x L by omega)
  omega

end E612.Aspen
