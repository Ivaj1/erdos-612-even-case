import EgretRoof
namespace E612.Egret
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
variable {r x L T u D : Int}

theorem room (hr : 16≤r) (ha : -15≤T) (hz : 20*L≤T+r+71) :
    r*(22*(r-3)*T+176*(r-3))≤22*(r-1)*(r*(T+16)-20*L) := by
  have := Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤T+r+71-20*L by omega)
  have := Int.mul_nonneg (show 0≤r+1 by omega) (show 0≤T+15 by omega)
  have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
  grind

theorem permitted (hr : 16≤r) (hs : 2*(x+L)<21*r-7) :
    grant r x L≤22*(r-1)*max 0 (reach r x L) ∨
    r*grant r x L≤22*(r-1)*(r*(reach r x L+16)-20*L) := by
  have c:=cap (x:=x) (L:=L) hr
  by_cases h : lift r x L≤roof r x L
  · left;unfold grant;omega
  right
  have b0 : 0<bonus r x L := by
    by_cases k : 0 < bonus r x L
    · exact k
    have z : bonus r x L=0 := by unfold bonus at k ⊢;omega
    have e : lift r x L=lower r x L := by unfold lift;rw [z];simp
    have : lower r x L ≤ roof r x L := by unfold lower roof;omega
    omega
  have j : r*(22*(r-3)*reach r x L+176*(r-3))≤22*(r-1)*(r*(reach r x L+16)-20*L) := by
    apply room hr <;> unfold bonus edge at b0 <;> unfold reach <;> omega
  have t : grant r x L≤22*(r-3)*reach r x L+176*(r-3) := by
    have :=Int.mul_nonneg (show 0≤r-3 by omega) (show 0≤16-bonus r x L by unfold bonus;omega)
    have :=Int.mul_nonneg (show 0≤r-13 by omega) (show 0≤3*r-40 by omega)
    rw [show grant r x L=lift r x L by unfold grant;omega]
    unfold lift lower;grind
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left t (by omega)) j

def bill (r T D u : Int) := 3*(22*(r-3)*(21*r-23-2*T)-(r-13)*(3*r-40)+11*(r-3)*u)-440*D

theorem rise (h : 16≤r) (s : T≤9*r-17) (d : 0≤D) (v : 0≤u) :
    (3*r-1)*bill (r+1) T D u ≥
    (3*r+2)*bill r T D u+396*(3*r-1)*(3*r+2) := by
  have :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
  unfold bill;grind

theorem slope (h : 16≤r) (s : x+L≤9*r-17) (d : 0≤x-L) :
    (3*r-1)*(3*lift (r+1) x L-440*(x-L)) ≥
    (3*r+2)*(3*lift r x L-440*(x-L))+396*(3*r-1)*(3*r+2) := by
  have z :=rise h s d (show 0≤bonus r x L by unfold bonus;omega)
  have u : 0≤bonus (r+1) x L-bonus r x L := by unfold bonus edge;omega
  have t:=Int.mul_nonneg (show 0≤3*r-1 by omega)
    (Int.mul_nonneg (show 0≤r-2 by omega) u)
  unfold lift lower reach; unfold bill at z;grind
end E612.Egret
