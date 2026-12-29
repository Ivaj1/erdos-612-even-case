import TideComplete
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem line (k L : Int) (g : 40≤k) (a : k+3≤L) (b : L≤2*k-1) :
    Window (2*k) L (12*L+2*k+3) (52*k+2-13*L) (L-1) (12*L+2*k-9) 14 13 1 := by
  refine ⟨?_,⟨(12*L+2*k+16)/14,?_⟩,⟨4*k+1-L,?_⟩,⟨L-1,?_⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  · omega

theorem useFit (hr : 16≤r) (f : 14≤q ∧ 1≤x ∧ 1≤z ∧ 1≤L ∧ 1≤R ∧
    sector r x L ∧ sector r R z ∧ x+y+z=27*r-9+q ∧ L+q=z+p ∧ R+q=x+w ∧
    Shore.fit r q x z p ∧ Shore.fit r q z x w) : Window r L x y z R p q w := by
  obtain ⟨a,b,c,d,e,g,h,i,j,k,l⟩:=f
  exact (Shore.rule hr a b c d e g h i j k).mpr l

theorem endLine (k : Int) (g : 40≤k) :
    Below (2*k) (14*k+27) (k+2) (14*k+1) (k+4) 2 0 2 := by
  have a : Window (2*k) (k+2) (14*k+27) (39*k-25) (k+3) (14*k+14) 13 14 1 := by
    apply useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
  have b : Window (2*k) (k+3) (14*k+14) (39*k-13) (k+4) (14*k+1) 13 14 1 := by
    apply useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega
  exact .move (by omega) (by decide) a (.move (by omega) (by decide) b (.stop (by omega) (by decide)))

theorem available (k : Int) (g : 40≤k) :
    Window (2*k) (k+4) (14*k+1) (39*k-5) (k+11) (14*k-14) 9 16 1 := by
  apply useFit (by omega);unfold sector Shore.fit Shore.cl Shore.H;omega

theorem toPeak (k : Int) (g : 40≤k) (i : Nat) (d : i≤k-3) :
    Below (2*k) (12*(k+2+i)+2*k+3) (k+2+i) (14*k+1) (k+4) (2+i) 0 (2+i) := by
  induction i with
  | zero =>
    rw [show ((0:Nat):Int)=0 from rfl, Int.add_zero,Int.add_zero,show 12*(k+2)+2*k+3=14*k+27 by omega]
    exact endLine k g
  | succ i ih =>
    have b:=ih (by omega)
    have f:=line k (k+2+(i.succ:Int)) g (by omega) (by omega)
    rw [show k+2+(i.succ:Int)-1=k+2+i by omega,
        show 12*(k+2+(i.succ:Int))+2*k-9=12*(k+2+i)+2*k+3 by omega] at f
    refine shiftRoad (Below.move (by omega) (by omega : 0≤2+(i.succ:Int)) f
      (shiftRoad b (by omega : 2+(i:Int)=2+(i.succ:Int)-(14+13+1-27)) rfl rfl)) rfl (by omega) (by omega)

theorem arrival (k : Int) (g : 40≤k) :
    Below (2*k) (26*k-9) (2*k-1) (14*k+1) (k+4) (k-1) 0 (k-1) := by
  have b:=toPeak k g (k-3).toNat (by omega)
  rw [show 12*(k+2+((k-3).toNat:Int))+2*k+3=26*k-9 by omega,
      show k+2+((k-3).toNat:Int)=2*k-1 by omega,show 2+((k-3).toNat:Int)=k-1 by omega] at b
  exact b
end E612.Tide
