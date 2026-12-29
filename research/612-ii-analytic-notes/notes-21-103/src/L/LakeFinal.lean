import LakeGate
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Case (r A B X Y C D h k y z R p q w : Int) : Prop where
  head : Front r A B X Y h
  tail : Back r X Y C D k
  cross : Window r D C y z R p q w
  endpt : 7≤q ∧ q<118 ∧ R≤z ∧ 0<C-D+z-R ∧ D≤C
  miss : ¬Bank.share (C-D) (z-R) (p+q+w-27) (2*(h-k)-Reef.tag r A B)
  amount : h-k≤14 ∧ (C+D≤10*r+1 ∨ (r≤25 ∧ k=0 ∧ 27≤p+q+w))
  charge : 26≤r → toll r A B≤25*h ∧ spare r<25*(k+max 0 (27-p-q-w))

theorem compress (hr : 16≤r) (g : Jetty.Off r A B C D M) :
    ∃ X Y h k y z R p q w N I j, M=h-k ∧ Case r A B X Y C D h k y z R p q w ∧
      Below r A B X Y h N h ∧ Descent r X Y C D k I j := by
  obtain ⟨_,t⟩ := g.reach
  obtain ⟨y,z,R,p,q,w,b,s,e,c,f⟩ := g.exitStep
  obtain ⟨X,Y,h,k,u,v,j,l,d,m,n,o⟩ := splitPath t
  have a := entry g.pos g.inside l o
  have z1 := back d
  have g1 := descent d
  have t1 := concat l (relax g1.1 (show 0≤h-h by omega))
  have g2 := (Bank.ends t).2.1
  unfold upper at g2
  have h1 := (low s.toStep).1
  have z2 := restriction hr g.pos g.inside t s e c f
  have z3 := (Bank.ends (forget l)).2.2
  have z4 := combined (forget g1.1)
  have := g1.2.1
  unfold problem at z2
  rw [m] at f
  refine ⟨X,Y,h,k,y,z,R,p,q,w,u,v,j,m,⟨a,z1,s,by omega,f,by omega,?_⟩,l,d⟩
  intro hi
  rw [Int.add_neg_eq_sub] at t1
  have := noRefund hi g.pos t1 s e f
  omega

open HalfCore
theorem witness {n : Nat} {a u : Harbor.Seq} (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y C D h k y z R p q w N I j, Case r A B X Y C D h k y z R p q w ∧
      Below r A B X Y h N h ∧ Descent r X Y C D k I j := by
  have g : Jetty.miss r := by
    apply Classical.byContradiction
    intro f
    have := Jetty.nine hr pos pa pu ha hu tr cc ((Jetty.criterion hr).mpr f)
    omega
  obtain ⟨A,B,C,D,M,f⟩ := g
  obtain ⟨X,Y,h,k,y,z,R,p,q,w,N,I,j,_,v,t,l⟩ := compress hr f
  exact ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,N,I,j,v,t,l⟩
end E612.Lake
