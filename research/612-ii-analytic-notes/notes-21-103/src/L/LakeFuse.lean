import LakeSide
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Shape (r A B X Y C D h k y z R p q w : Int) : Prop
    extends Case r A B X Y C D h k y z R p q w where
  upArch : account r A B h≤account r X Y 0
  downArch : account r X Y 0≤account r C D k
  upWing : income r A-income r X≤440*(13*(Y-B)+37*h)
  downWing : income r X-income r C≤440*(13*(D-Y)-37*k)

theorem shape {j : Nat} (s : Case r A B X Y C D h k y z R p q w)
    (a : Below r A B X Y h M h) (d : Descent r X Y C D k N j) :
    Shape r A B X Y C D h k y z R p q w := by
  have t := (descent d).1
  have f := archWalk a
  have g := archWalk t
  rw [Int.sub_self] at f
  rw [show (0:Int)- -k=k by omega] at g
  have := wingRoad (forget t)
  exact ⟨s,f,g,wingRoad (forget a),by omega⟩

open HalfCore
theorem reduced {n : Nat} {a u : Harbor.Seq} (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y C D h k y z R p q w N I j, Shape r A B X Y C D h k y z R p q w ∧
      Below r A B X Y h N h ∧ Descent r X Y C D k I j := by
  obtain ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,N,I,j,s,v,t⟩ := witness hr pos pa pu ha hu tr cc bad
  exact ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,N,I,j,shape s v t,v,t⟩

theorem coarseOnly : Case 80 995 105 465 112 262 257 12 15 1637 268 251 5 16 5 := by
  have f : Front 80 995 105 465 112 12 := by
    constructor <;> first | (unfold sector;decide +kernel) | decide +kernel
  exact ⟨f,back example80.1,example80.2,by decide,by unfold Bank.share;decide +kernel,
    by decide,by decide +kernel⟩

theorem ruledOut (g : Shape 80 995 105 465 112 262 257 h 15 1637 268 251 5 16 5) : False := by
  have i := g.upWing
  have b := g.miss
  have : Reef.tag 80 995 105=7 := by decide +kernel
  unfold Bank.share at b
  rw [this] at b
  unfold income at i
  omega

theorem residual : Shape 80 995 100 465 112 262 257 18 15 1637 268 251 5 16 5 := by
  have f : Front 80 995 100 465 112 18 := by
    constructor <;> first | (unfold sector;decide +kernel) | decide +kernel
  exact ⟨⟨f,back example80.1,example80.2,by decide,by unfold Bank.share;decide +kernel,
    by decide,by decide +kernel⟩,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel⟩
end E612.Lake
