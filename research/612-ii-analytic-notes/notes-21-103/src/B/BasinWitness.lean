import BasinHead
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem rightContact (s : Window r L x y z R p q w) (a : r≤L) (e : p+q+w≤27) :
    2≤w := by
  have :=s.hw
  by_cases f : w=1
  · subst w
    have :=(Shore.capExact s e).1
    have :=(Shore.bounds s.hz s.hw).2.2
    have :=lowTotal s.toStep e;have :=s.left;omega
  omega

theorem atStart (s : Stage r A B C D p q w k N) (a : 6*r<5*B) :
    6*r<5*D ∧ 2≤w := by
  have u:=first s
  obtain ⟨y,z,R,win,_⟩:=s.step
  have :=order s
  have :=rightContact win (by omega) (by omega)
  omega

structure Fail (r A B X Y C D h k y z R p q w : Int) : Prop where
  start : 1≤B ∧ sector r A B
  branch : origin r X Y C D k
  cross : Window r D C y z R p q w
  cut : 7≤q ∧ q<118 ∧ R≤z ∧ 0<C-D+z-R ∧ D≤C
  miss : ¬ Bank.share (C-D) (z-R) (p+q+w-27) (2*(h-k)-Reef.tag r A B)
  loss : spare r<25*(k+max 0 (27-p-q-w))
  issue : 2*(h-effective k (C-D) (z-R) (p+q+w-27))≤Reef.tag r A B
  check : ¬test r X Y (effective k (C-D) (z-R) (p+q+w-27))
  each : ∀ U V M J, Below r A B U V M J h →
      ¬excludes r U V (effective k (C-D) (z-R) (p+q+w-27)) (h-M)
  small : 50*(effective k (C-D) (z-R) (p+q+w-27)+3)≤11*r →
    6*r<5*Y ∧ 4*X≤27*r ∧ (X<4*r → 67*r<52*Y) ∧ (p+q+w≤27 → 2≤w)

open HalfCore
theorem necessary {n : Nat} {a u : Harbor.Seq} (hr : 80≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y C D h k y z R p q w N I j, Fail r A B X Y C D h k y z R p q w ∧
      Below r A B X Y h N h ∧ Descent r X Y C D k I j := by
  obtain ⟨A,B,U,V,C,D,h,k,y,z,R,p,q,w,N,I,j,s,v,t⟩ :=
    Lake.necessary (by omega) pos pa pu ha hu tr cc bad
  obtain ⟨X,Y,n,m,i,f,l,a⟩:=lastPeak v t
  refine ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,n,m,i,?_,f,l⟩
  have d:=s.miss
  have b:=s.head.start.1
  have e:=s.head.start.2.2
  have o:2*(h-effective k (C-D) (z-R) (p+q+w-27))≤Reef.tag r A B := by
    unfold Bank.share at d;unfold effective;omega
  have u:spare r<25*(k+max 0 (27-p-q-w)) :=(s.charge (by omega)).2
  refine ⟨⟨b,e⟩,a,s.cross,s.endpt,d,u,o,fun z => d (enoughShare hr b e f z),
    fun _ _ _ _ t x => d (intervalShare hr b e t x),?_⟩
  intro small
  have bc : 6*r<5*Y ∧ 4*X≤27*r := by
    rcases a with ⟨rfl,rfl,rfl⟩|⟨a1,a2,a3,a4,a5,a6,a7,a8⟩
    · have h0 := height hr b e f o small s.cross (by unfold spare at u;omega)
      omega
    · have h0 := height hr b e f o small a7 a8;omega
  have :=descent l
  exact ⟨bc.1,bc.2,lowSide hr b e f o small,rightContact s.cross (by omega)⟩
end E612.Basin
