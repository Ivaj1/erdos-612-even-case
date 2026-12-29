import BankRise
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

theorem shift (hr : 16≤r) (h : 0≤w) (b : R-x≤w) : F r R-F r x≤360*w := by
  unfold F;omega

theorem outer (hr : 16≤r) (h : 0≤w) (b : R-x≤w) (v : r≤x) : F r R-F r x≤180*w := by
  unfold F;omega

theorem inner (hr : 16≤r) (h : x≤r) (b : r≤R) : F r R-F r x≤180*(R-x)+180*(r-x) := by
  unfold F;omega

theorem prices (s : Step r L x y z R p q w) (d : L≤x) (e : z≤R) :
    F r R-F r x≤360*(p+q+w-27) ∧
    F r R-F r x+180*(T r R z-T r x L)≤360*(p+q+w-27) ∧
    (p+q+w≤26 → T r x L=0 ∧ T r R z=0) := by
  by_cases v : p+q+w≤26
  · obtain ⟨e,f,_⟩:=size s v
    have b := lossPay s v
    exact ⟨b,by omega,fun _ => ⟨e,f⟩⟩
  obtain ⟨a,b⟩:=rise s d (by omega)
  have h:=shift s.hr (by omega : 0≤p+q+w-27) a
  refine ⟨h,?_,by omega⟩
  by_cases j : r≤x
  · have := outer s.hr (by omega : 0≤p+q+w-27) a j
    omega
  have := s.left;have := s.right;have := s.hr;have := s.hp;have := s.hq
  by_cases f : 9*r<R+z
  · have := inner s.hr (by omega : x≤r) (by omega : r≤R)
    unfold T;omega
  unfold T;omega

theorem finalF (hr : 16≤r) (h : 0≤B) (e : B≤A) :
    919*r+1440 ≤ F r A+180*T r A B+42*(27*r-38-2*A-2*B) := by
  unfold F T;omega
end E612.Bank
