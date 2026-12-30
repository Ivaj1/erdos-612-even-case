import OrielBase
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

def localPay (q p w : Int) :=
  speed (p*(2*q-27)) (q-p-w)*(q-w)+speed (w*(2*q-27)) (q-p-w)*(q-p)
def fits (q p w : Int) : Bool :=
  decide (w≤p → q-p-w≤w*(2*q-27) → 1000*(27-q-p-w)≤localPay q p w)

theorem arithmetic :
    (List.range 9).all (fun j=>
      (List.range (9-j)).all (fun l=>
       (List.range (9-j-l)).all (fun n=>fits ((j:Int)+14) ((l:Int)+2) ((n:Int)+2)))) = true := by
  decide

theorem slopes (hq : 14≤q) (hp : 2≤p) (hw : 2≤w) (h : q+p+w≤26)
    (s : w≤p) (f : q-p-w≤w*(2*q-27)) :
    1000*(27-q-p-w)≤localPay q p w := by
  have e:=List.all_eq_true.mp arithmetic (q-14).toNat (List.mem_range.mpr (by omega))
  have v:=List.all_eq_true.mp e (p-2).toNat (List.mem_range.mpr (by omega))
  have k:=List.all_eq_true.mp v (w-2).toNat (List.mem_range.mpr (by omega))
  rw [show ((q-14).toNat:Int)+14=q by omega,show ((p-2).toNat:Int)+2=p by omega,
    show ((w-2).toNat:Int)+2=w by omega] at k
  exact of_decide_eq_true k s f

theorem rightRate (s : Step r L x y z R p q w) (m0 : p+q+w≤26) (h : w≤p) :
    9900000*(27-p-q-w)≤F r x-F r R+(F r z-F r L) := by
  obtain ⟨a,_,_⟩ :=load s m0
  obtain ⟨b,_,_⟩ :=load s.rev (by omega)
  obtain ⟨hq,hw,hp,_,_,_⟩ :=size s (by omega)
  have hr:=s.hr
  rw [show q-w-p=q-p-w by omega] at b
  have f : q-p-w≤w*(2*q-27) := by
    by_cases e : w*(2*q-27)<q-p-w
    · have :=Int.mul_le_mul_of_nonneg_right (show w*(2*q-27)≤q-p-w-1 by omega)
        (show 0≤r by omega)
      have :=Int.mul_le_mul_of_nonneg_left s.hz (show 0≤q-p-w by omega)
      grind
    omega
  have v:=slopes hq hp hw (by omega) h f
  have h1:=s.hi;have h2:=s.lo
  have ax:=back hr (by omega) a (show R≤x by omega)
  have az:=back hr (by omega) b (show L≤z by omega)
  rw [show x-R=q-w by omega,Int.mul_assoc] at ax
  rw [show z-L=q-p by omega,Int.mul_assoc] at az
  unfold localPay at v
  omega

theorem allRate (s : Step r L x y z R p q w) (m0 : p+q+w≤26) :
    9900000*(27-p-q-w)≤F r x-F r R+(F r z-F r L) := by
  by_cases h : w≤p
  · exact rightRate s m0 h
  have :=rightRate s.rev (by omega) (by omega)
  omega
end E612.Oriel
