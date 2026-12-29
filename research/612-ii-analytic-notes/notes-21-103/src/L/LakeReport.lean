import LakeMargin
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Frame (r A B X Y C D h k y z R p q w : Int) : Prop
    extends Shape r A B X Y C D h k y z R p q w where
  startMargin : room r A B X → 22000<gap r A B X Y h
  endMargin : room r X Y C → 22000<gap r X Y C D (-k)
  fullMargin : room r A B C → 22000<gap r A B C D (h-k)

theorem frame {j : Nat} (s : Shape r A B X Y C D h k y z R p q w)
    (a : Below r A B X Y h M h) (d : Descent r X Y C D k N j) :
    Frame r A B X Y C D h k y z R p q w := by
  have t := forget (descent d).1
  have b := forget a
  have c := Bank.chain b t
  rw [Int.add_neg_eq_sub] at c
  exact ⟨s,three b,three t,three c⟩

open HalfCore
theorem necessary {n : Nat} {a u : Harbor.Seq} (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) :
    ∃ A B X Y C D h k y z R p q w N I j, Frame r A B X Y C D h k y z R p q w ∧
      Below r A B X Y h N h ∧ Descent r X Y C D k I j := by
  obtain ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,N,I,j,s,v,t⟩ := reduced hr pos pa pu ha hu tr cc bad
  exact ⟨A,B,X,Y,C,D,h,k,y,z,R,p,q,w,N,I,j,frame s v t,v,t⟩

theorem limitOfProjection : Frame 80 995 99 465 112 262 257 18 15 1637 268 251 5 16 5 := by
  have f : Front 80 995 99 465 112 18 := by
    constructor <;> first | (unfold sector;decide +kernel) | decide +kernel
  refine ⟨⟨⟨f,back example80.1,example80.2,by decide,by unfold Bank.share;decide +kernel,
    by decide,by decide +kernel⟩,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel⟩,?_,?_,?_⟩
  all_goals unfold room;decide +kernel
end E612.Lake
