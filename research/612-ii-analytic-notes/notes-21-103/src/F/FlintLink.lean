import FlintRoad
namespace E612.Flint
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def holds (r : Int) := ∀ A B C D u n b y z R p q w, openKey r A B b →
  Road r (band r) A B C D u n → Window r D C y z R p q w → R≤z →
  Sea.bill (C-D) (z-R) (p+q+w-27)≤((b+2*u:Int):Rat)

theorem enough (hr : 10000≤r) (g : 1≤B) (a : sector r A B)
    (t : Below r A B X Y h N h) (s : Window r Y X y z R p q w) (i : p+q+w≤26)
    (v : 2*h-tag r A B<2*r) (f : holds r) :
    funded r X Y (2*h-tag r A B) := by
  intro C D k M o y0 z0 R0 p0 q0 w0 u end0 cr
  have b : B≤A:=(Bank.ends (Lake.forget t)).1
  obtain ⟨x,L,I,l,⟨a0,j,y',z',R',p',q',w',j0,lo⟩⟩:=firstTurn t rfl s i
  obtain ⟨t0,j1⟩:=initial hr g a b l j0 lo
  have mx : h-I≤r := by have :=t0.1;omega
  have e:=Lake.descent u
  have r0:=Lake.concat j (Lake.relax e.1 (show 0≤h-I-(h-I) by omega))
  have b0 : band r C D := by
    have :=(Bank.size s.toStep i).2.2.1
    have d : D≤C:=(Bank.ends (Lake.forget e.1)).2.1
    have :=end0.hL;have : 0≤(o:Int) := by omega
    unfold band;omega
  rcases cut hr r0 mx t0 b0 end0.hL with m|m
  · have t1:=inward t0 (Bank.ends m).1 j1 hr
    have y1:=f _ _ _ _ _ _ _ _ _ _ _ _ _ t1 m end0 cr
    rwa [show 2*I-tag r A B+2*(h-I+ -k)=2*h-tag r A B-2*k by omega] at y1
  obtain ⟨x1,L1,m1,n1,t1,r1⟩:=m
  have y1:=f _ _ _ _ _ _ _ _ _ _ _ _ _ t1 r1 end0 cr
  rwa [show 2*I-tag r A B+2*(h-I+ -k-m1)+2*m1=2*h-tag r A B-2*k by omega] at y1

open HalfCore Harbor

theorem nine (hr : 10000≤r) (f : holds r) {a u : Harbor.Seq} {n : Nat}
    (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*9*n≤HalfCore.total a 0 n := by
  apply Int.le_of_not_gt;intro d
  obtain ⟨A,B,X,Y,h,N,y,z,R,p,q,w,b,i,j,l,t,v,g,e,lt0,lt1,m,k,o,c,n0,t1,z0,z1,s⟩:=
    Sill.residual (by omega) pos pa pu ha hu tr cc d
  subst b
  exact s (enough hr j l t v g lt0 f)
end E612.Flint
