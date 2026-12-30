import MyrtleBase
namespace E612.Myrtle
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def localPay (q p w : Int) :=
  speed (p*(2*q-24)) (q-p-w)*(q-w)+speed (w*(2*q-24)) (q-p-w)*(q-p)
def fits (q p w : Int) : Bool :=
  decide (w≤p → 10000*(24-q-p-w)≤localPay q p w)

theorem arithmetic :
    (List.range 9).all (fun j=>
      (List.range (9-j)).all (fun l=>
       (List.range (9-j-l)).all (fun n=>fits ((j:Int)+13) ((l:Int)+1) ((n:Int)+1)))) = true := by
  decide

theorem slopes (hq : 13≤q) (hp : 1≤p) (hw : 1≤w) (h : q+p+w≤23)
    (s : w≤p) :
    10000*(24-q-p-w)≤localPay q p w := by
  have e:=List.all_eq_true.mp arithmetic (q-13).toNat (List.mem_range.mpr (by omega))
  have v:=List.all_eq_true.mp e (p-1).toNat (List.mem_range.mpr (by omega))
  have k:=List.all_eq_true.mp v (w-1).toNat (List.mem_range.mpr (by omega))
  rw [show ((q-13).toNat:Int)+13=q by omega,show ((p-1).toNat:Int)+1=p by omega,
    show ((w-1).toNat:Int)+1=w by omega] at k
  exact of_decide_eq_true k s

theorem rightRate (s : Step r L x y z R p q w) (m0 : p+q+w≤23) (h : w≤p) :
    92400000*(24-p-q-w)≤F r x-F r R+(F r z-F r L) := by
  obtain ⟨a,_,_⟩ :=load s m0
  obtain ⟨b,_,_⟩ :=load s.rev (by omega)
  obtain ⟨hq,hw,hp,_,_,_⟩ :=size s (by omega)
  have hr:=s.hr
  rw [show q-w-p=q-p-w by omega] at b
  have v:=slopes hq hp hw (by omega) h
  have h1:=s.hi;have h2:=s.lo
  have ax:=back hr (by omega) a (show R≤x by omega)
  have az:=back hr (by omega) b (show L≤z by omega)
  rw [show x-R=q-w by omega,Int.mul_assoc] at ax
  rw [show z-L=q-p by omega,Int.mul_assoc] at az
  unfold localPay at v
  omega

theorem allRate (s : Step r L x y z R p q w) (m0 : p+q+w≤23) :
    92400000*(24-p-q-w)≤F r x-F r R+(F r z-F r L) := by
  by_cases h : w≤p
  · exact rightRate s m0 h
  have :=rightRate s.rev (by omega) (by omega)
  omega
end E612.Myrtle
