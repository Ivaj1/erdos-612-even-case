import QuayLoss
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


open scoped Classical

noncomputable def fare (r x p q w : Int) : Int :=
  if 19*(27-p-q-w)≤2*q-p-w then max 697 (rate r x)
  else if short p q w then 328 else 451

theorem priced (s : Step r L x y z R p q w) (a : L≤x) (i : zone r x L)
    (g : p+q+w≤26) :
    coin r x L+fare r x p q w*(27-p-q-w)≤coin r R z ∧ rate r x≤fare r x p q w := by
  unfold fare
  split
  · rename_i h;exact ⟨fast s a i g h,by omega⟩
  exact slow s a i g (by omega)

theorem one (s : Step r L x y z R p q w) (a : L≤x) (u : 0≤h) (i : keep r x L h)
    (v : p+q+w-27≤h) :
    keep r R z (h-(p+q+w-27)) ∧ credit r x L h≤credit r R z (h-(p+q+w-27)) := by
  have t:=(size u i).1
  have f : coin r x L≤coin r R z+rate r x*(p+q+w-27) := by
    by_cases c : 28≤p+q+w
    · exact gain s u i v c
    by_cases c : p+q+w=27
    · have l:=neutral s a t c
      rw [show p+q+w-27=0 by omega,Int.mul_zero];omega
    obtain ⟨l,m⟩:=priced s a t (by omega)
    have :=Int.mul_le_mul_of_nonneg_right m (by omega : 0≤27-p-q-w)
    rw [show p+q+w-27= -(27-p-q-w) by omega,Int.mul_neg];omega
  have :=horizontal s a;have :=s.right
  have :=shift (x:=x) (R:=R) u v (by omega) s.hr
  unfold keep credit at *;omega

theorem path (t : Below r A B C D M N h) (g : keep r A B h) :
    credit r A B h≤credit r C D (h-M) ∧ keep r C D (h-M) := by
  induction t with
  | @stop A B h a b => simp [g]
  | @move L x y z R p q w C D M N h a b s t ih =>
    have h0 : p+q+w-27≤h := by have :=(roof t).1;omega
    obtain ⟨d,f⟩:=one s.toStep a b g h0
    obtain ⟨i,j⟩:=ih d
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    exact ⟨Int.le_trans f i,j⟩

theorem zero (r x : Int) : levy r x 0=0 := by simp [levy,fee]

theorem pass (s : Stage r A B C D p q w k N) (g : zone r A B) :
    zone r C D ∧ coin r A B≤coin r C D := by
  obtain ⟨l,i⟩:=path (Lake.paid s) ((init _ _ _).mpr g)
  have :=s.debit
  refine ⟨(size (by omega) i).1,?_⟩
  have m:=less (r:=r) (x:=C) (h:=0) (k:=0- -k) (by omega) (by omega)
  unfold credit at l;rw [zero] at l;rw [zero] at m;omega

theorem pay (s : Stage r A B C D p q w k N) (g : zone r A B) (d : 0<k) :
    coin r A B+fare r A p q w*k≤coin r C D := by
  obtain ⟨y,z,R,u,h,n,t,f,_⟩:=s.step
  have b:=Lake.roof t
  have a:=s.start;have v:=s.debit
  have rt : keep r A B 0 := (init _ _ _).mpr g
  have x0:=(one u.toStep a (by omega) rt (by omega)).1
  have :=less (r:=r) (x:=R) b.1 (by omega : h≤0-(p+q+w-27))
  have j : keep r R z h := by unfold keep credit at *;omega
  have e:=(path t j).1
  unfold credit at e
  rw [Int.sub_self,zero] at e
  have :=horizontal u.toStep a
  have hr:=u.hr;have :=u.right;have :=u.left
  have o:=shift (r:=r) (x:=A) (R:=R) (m:= -h) (h:=0) (by omega) (by omega)
    (by omega) (by omega)
  rw [zero,show 0- -h=h by omega,Int.mul_neg] at o
  obtain ⟨l,m⟩:=priced u.toStep a g (by omega)
  have :=Int.mul_le_mul_of_nonneg_right m b.1
  have :=congrArg (fun z => fare r A p q w*z) f
  grind
end E612.Quay
