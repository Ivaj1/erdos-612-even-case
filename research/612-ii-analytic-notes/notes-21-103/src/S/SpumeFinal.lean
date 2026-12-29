import SpumeLength
namespace E612.Spume
open Shoal Breaker
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


theorem bandPay (hr : rangeOK r b) (g : core r A B (level5 r b) 0) : funded r A B b := by
  have d : 126*r-348≤level5 r b := by unfold level5;unfold rangeOK at hr;omega
  apply relay (P:=fun x L c => core r x L (level5 r b) 0 ∧ count r b (x-L)≤950*c)
    _ _ ⟨g,(costBound hr _).2⟩
  · intro A B C D p q w k N s c h
    have :=Lake.first s
    have u:=over5 (Lake.paid s) hr.1 h.1 d
    have v:=(view5 (by omega : 0≤0- -k) u)
    refine Or.inr ⟨(zero5 _ _ _ _).mpr v,?_⟩
    by_cases i : 0<k
    · obtain ⟨y,z,R,u,_⟩:=s.step
      have j:=(delivered u.toStep s.start hr.1 h.1 d (by omega)).2
      obtain ⟨t,j1,j2⟩:=inBand u.toStep s.start (by omega) hr j
      have m:=Lake.ratio s
      rw [show 27-p-q-w=1 by omega,show k=1 by omega] at m
      have :=countMove t (d:=C-D) (by omega) (by omega) j2
      omega
    have :=Lake.order s
    have :=countLess r b (show C-D≤A-B by omega);omega
  intro L x y z R p q w u a i c h
  have :=(costBound hr (x-L)).1
  apply finishBill (d:=19) u.toStep a i (by omega) _ (by decide)
  intro v
  obtain ⟨j,l,o⟩:=inBand u.toStep a v hr (delivered u.toStep a hr.1 h.1 d v).2
  have :=u.left;have :=u.right
  have :=countEnd j (by omega) (by omega)
  omega

theorem extended (hr : 300≤r) (a : sector r A B) (g : 1≤B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (v : p+q+w≤26)
    (e : 100*(2*h-tag r A B)≤33*r-1000) :
    funded r X Y (2*h-tag r A B) := by
  by_cases f : 100*(2*h-tag r A B)≤19*r-900
  · exact lowBudget hr a g t s v f
  obtain ⟨x,L,I,l,j⟩:=launch5 hr a g t s v e
  have d : 126*r-348≤level5 r (2*h-tag r A B) := by unfold level5;omega
  have o:=over5 l hr j d
  rw [Int.sub_self] at o
  exact bandPay ⟨hr,by omega,e⟩ o

open HalfCore Harbor

theorem residual5 (hr : 300≤r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (d : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y h N y z R p q w b, 1≤A ∧ 1≤B ∧ sector r A B ∧
    Below r A B X Y h N h ∧ Window r Y X y z R p q w ∧ p+q+w≤26 ∧
    b=2*h-tag r A B ∧ b<2*r ∧ 33*r-1000<100*b ∧ region r X Y b ∧
    12*potential r A B+624*(h+2*N)≤12*potential r X Y+debit r A h ∧
    ¬safe r 25 3 X Y b ∧
    (∀ n a c : Int, limit n a c → 2*(X-Y)≤n*b → ¬safe r a c X Y b) ∧
    ¬Quay.tested r X Y b ∧ ¬funded r X Y b := by
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,f,e,lt0,_,_,_,_,m,k,o,c,n0,s⟩:=
    Breaker.remaining (by omega) pos pa pu ha hu tr cc d
  subst b
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,i,j,l,t,v,f,rfl,lt0,?_,m,k,o,c,n0,s⟩
  by_cases w0 : 100*(2*h-tag r A B)≤33*r-1000
  · exact False.elim (s (extended hr l j t v f w0))
  omega
end E612.Spume
