import Odd.PathCode
import Odd.Runs
import Odd.RouteTail

namespace E612.Odd.PathCode
open Stroke
variable {k r d a c p u v w m : ℕ}
set_option maxHeartbeats 2000000

theorem room_ok (h : room k a u c w = true) : Room k a u c w := by
  rw [room,Nat.ble_eq] at h
  unfold Room
  exact_mod_cast h

theorem fits_ok (h : fits k d a c u v w = true) : Fit k d u v w a c := by
  simp only [fits,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,e⟩,f⟩,g⟩ := h
  have B : (d:ℤ)+u-a-c = ↑(d+u-a-c:ℕ) := by omega
  have F : (c:ℤ)+v-u = ↑(c+v-u:ℕ) := by omega
  unfold Fit
  dsimp only
  rw [B,F]
  exact ⟨by omega,by omega,by omega,by omega,room_ok e,room_ok f,room_ok g⟩

theorem single_ok (hr : 2 ≤ r) (h : single r d a c p u v w = true) :
    Start (2*r) d ⟨c,p⟩ a ⟨c+v-u,w⟩ (a+w-v) 3 (d+v) := by
  simp only [single,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,ua⟩,vb⟩,wc⟩,na⟩,ga⟩,prev⟩,ab⟩,bc⟩ := h
  exact Stroke.prepend (b:=⟨c,p⟩) (n:=0) (m:=0) (c:=c+v-u) (y:=a+w-v) (x:=d+u-a-c) (u:=u) hr hu hv hw ua (by omega) (by omega)
    ga prev ab bc (by simp only; omega) (by omega) (by omega) (.nil _ _)

theorem stride_ok (hr : 2 ≤ r) (h : stride r d a c p u v w m = true) :
    Line (2*r) d ⟨c,p⟩ a ⟨c+m*v-m*u,w⟩ (a+m*w-m*v) (3*m) (m*(d+v)) := by
  unfold stride at h
  split at h
  next he =>
    rw [Nat.beq_eq] at he
    subst m
    simp only [one_mul,mul_one]
    exact (single_ok hr h).line
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hp⟩,hm⟩,ha⟩,hc⟩,g⟩,f₀⟩,f₁⟩ := h
  have ea : Stroke.move a w v m = ↑(a+m*w-m*v:ℕ) := by
    unfold Stroke.move
    rw [mul_sub,Nat.cast_sub ha]
    push_cast
    ring
  have ec : Stroke.move c v u m = ↑(c+m*v-m*u:ℕ) := by
    unfold Stroke.move
    rw [mul_sub,Nat.cast_sub hc]
    push_cast
    ring
  have f : Fit (2*r) d u v w (Stroke.move a w v m) (Stroke.move c v u m) := by
    rw [ea,ec]
    exact fits_ok f₁
  have path := Stroke.run hu hv hw hp hm (fits_ok f₀) f (room_ok g)
  rw [ea,ec] at path
  simpa only [tile,Int.toNat_natCast] using path

end E612.Odd.PathCode
