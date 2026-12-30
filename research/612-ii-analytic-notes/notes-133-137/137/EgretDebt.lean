import Std
namespace E612.Egret
set_option maxHeartbeats 4000000
variable {d x y i j p q u v g k t A B : Int}

def covers (d x p q : Int) := 0 < x → x ≤ p ∧ x ≤ q+d

theorem take (h : covers d y u v) (eu : 0≤u) (hi : i≤d)
    (hz : x≤g+y) (l : g+u≤p) (a : g+min v (u-i)≤q)
    (z : 0<g → g-i≤q) : covers d x p q := by
  unfold covers at *;omega

theorem spend (h : covers d x p q) (hk : 0≤k) (cap : p≤t)
    (amt : y≤x-20000*k) (m : 20000*k≤t → p-20000*k≤u ∧ q-20000*k≤v) :
    covers d y u v := by unfold covers at *;omega

/-- A trace alternates a forced edge with a possibly empty run. -/
inductive Trace (d : Int) : Int → Int → Int → Prop where
 | stop {y u v : Int} (last : y≤0) : Trace d y u v
 | force {x y u v g p q i : Int} (tail : Trace d y u v)
   (eu : 0≤u) (hi : i≤d) (hz : x≤g+y)
   (l : g+u≤p) (a : g+min v (u-i)≤q)
   (z : 0<g → g-i≤q) : Trace d x p q
 | run {x y p q t k u v : Int} (tail : Trace d x p q)
   (hk : 0≤k) (cap : p≤t) (amt : y≤x-20000*k)
   (m : 20000*k≤t → p-20000*k≤u ∧ q-20000*k≤v) : Trace d y u v

theorem Trace.bound (t : Trace d x p q) : covers d x p q := by
  induction t with
  | stop h => unfold covers;omega
  | force _ eu hi hz l a z ih => exact take ih eu hi hz l a z
  | run _ hk c a m ih => exact spend ih hk c a m

theorem close (t : Trace d y u v) (a : i≤d) (s : x≤g+y) (w : g+max 0 (v+i)≤A)
    (h : A+d-i≤B) : x≤B := by
  have h:=t.bound
  unfold covers at h
  omega
end E612.Egret
