import Arms
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}

variable {c d : Int}

theorem splitHigh (s : Step r L x y z R p q w) (t : hard p q w)
    (h : 13≤q) (wide : 9*(r-1)≤x)
    (hm : 0<M) (gx : den (r-1) x*i=M) (gr : den (r-1) R*j=M)
    (gz : den (r-1) z*c=M) (gl : den (r-1) L*d=M) :
    0≤16*M*(p+q+w-27)+(f (r-1) M x i-f (r-1) M R j)+
      (f (r-1) M z c-f (r-1) M L d) := by
  obtain ⟨a,b,l,k,u⟩ := high s t h
  have pay := u wide
  have hr := s.hr; have hp := s.hp; have hw := s.hw; have hz := s.hz
  have g : 27≤p+q+w := by
    by_cases t : p+q+w<27
    · have := peak s t; omega
    omega
  obtain ⟨rfl,rfl⟩ : R=x-(q-w) ∧ L=z-(q-p) := by have := s.left;have := s.right;omega
  have big : 5≤p := by
    by_cases t : p≤4
    · have u := s.first; have hy := s.hy
      have := Seams.nn (show 0≤p by omega) (show 0≤y by omega)
      have := Seams.nn (show 0≤4-p by omega) (show 0≤2*r*q by have := Seams.nn (show 0≤r by omega) (show 0≤q by omega);grind)
      have := Int.mul_pos (show 0<q by omega) (show 0<x-8*r by omega)
      grind
    omega
  have tx := (backward (by omega) hm s.hx s.hR k gx gr).2.2.2 wide (by omega)
  have tz := (backward (by omega) hm s.hz s.hL l gz gl).1
  have := mul (show 0≤M by omega) (show 0≤3*(q-w)-(q-p)+32*(p+q+w-27) by omega)
  grind

theorem splitLow (s : Step r L x y z R p q w) (t : hard p q w)
    (h : q≤12) (o : w≤p)
    (hm : 0<M) (gx : den (r-1) x*i=M) (gr : den (r-1) R*j=M)
    (gz : den (r-1) z*c=M) (gl : den (r-1) L*d=M) :
    0≤16*M*(p+q+w-27)+(f (r-1) M x i-f (r-1) M R j)+
      (f (r-1) M z c-f (r-1) M L d) := by
  obtain ⟨k,u,b⟩ := far s t h o
  have hr := s.hr
  obtain ⟨rfl,rfl⟩ : R=x-(q-w) ∧ L=z-(q-p) := by have := s.left;have := s.right;omega
  have tx := (backward (by omega) hm s.hx s.hR k gx gr).2.2.1 u
  have tz := anyJump (by omega) hm s.hz s.hL gz gl
  have := mul (show 0≤M by omega) (show 0≤32*(p+q+w-27)+6*(q-w)-loss (q-p) by omega)
  grind

theorem transfer (s : Step r L x y z R p q w)
    (hm : 0<M) (gx : den (r-1) x*i=M) (gr : den (r-1) R*j=M)
    (gz : den (r-1) z*c=M) (gl : den (r-1) L*d=M) :
    0≤16*M*(p+q+w-27)+(f (r-1) M x i-f (r-1) M R j)+
      (f (r-1) M z c-f (r-1) M L d) := by
  have hr := s.hr; have kl := s.left; have kr := s.right
  by_cases h : hard p q w
  · have h' : hard w q p := by unfold hard at *;omega
    by_cases low : q≤12
    · by_cases l : w≤p
      · exact splitLow s h low l hm gx gr gz gl
      have := splitLow (Seams.flip s) h' low (by omega) hm gz gl gx gr
      grind
    by_cases l : 9*(r-1)≤x
    · exact splitHigh s h (by omega) l hm gx gr gz gl
    by_cases fz : 9*(r-1)≤z
    · have := splitHigh (Seams.flip s) h' (by omega) fz hm gz gl gx gr
      grind
    obtain ⟨qh,_,zp,xw,_⟩ := high s h (by omega)
    have e : x+z+(2*q-27)*(r-1)+q-18=2*r*q-y := by have := s.triple;grind
    have loc : Local (r-1) x z p q w :=
      ⟨by omega,s.hx,s.hz,s.hp,s.hq,s.hw,by rw [e];have := s.first;grind,
        by rw [e];have := s.last;grind⟩
    have k := inside loc
      (jumpOf loc.pos hm s.hx s.hR (by omega) (show x-(q-w)=R by omega) gx gr)
      (jumpOf loc.pos hm s.hz s.hL (by omega) (show z-(q-p)=L by omega) gz gl)
      (.inl qh)
    have := mul (show 0≤M by omega)
      (show 0≤lift (r-1) x-lift (r-1) R+lift (r-1) z-lift (r-1) L by unfold lift;omega)
    have := congrArg (fun t:Int => M*t) s.left
    have := congrArg (fun t:Int => M*t) s.right
    unfold f
    grind (ringSteps := 200000)
  obtain ⟨rfl,rfl⟩ : R=x-(q-w) ∧ L=z-(q-p) := by omega
  have tx := anyJump (by omega) hm s.hx s.hR gx gr
  have tz := anyJump (by omega) hm s.hz s.hL gz gl
  have := mul (show 0≤M by omega)
    (show 0≤32*(p+q+w-27)-loss (q-w)-loss (q-p) by unfold hard at h;omega)
  grind
end E612.Spine
