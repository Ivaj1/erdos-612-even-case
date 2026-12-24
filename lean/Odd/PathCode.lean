import Odd.Ramp

/-! Certificates with variable caps. A word denotes a run of equal triples.
A singleton uses exact ceiling division, longer runs use two affine tests. -/
namespace E612.Odd.PathCode
open Ramp (cells)

def room (k a u b v : Nat) :=
  Nat.ble (a*v+b*u+u*v) (k*u*v)

def fits (k d a c u v w : Nat) :=
  let b := d+u-a-c
  let f := c+v-u
  Nat.ble u a && Nat.ble (v+a+c) (d+u) && Nat.ble (w+u) (c+v) &&
    room k a u b v && room k b v f w && room k c w a u

def single (r d a c p u v w : Nat) :=
  let b := d+u-a-c
  let f := c+v-u
  Nat.ble 1 u && Nat.ble 1 v && Nat.ble 1 w && Nat.ble u a &&
    Nat.ble (v+a+c) (d+u) && Nat.ble (w+u) (c+v) && Nat.ble v (a+w) &&
    Nat.ble (cells a u) r && Nat.ble (cells c p + cells a u) (2*r) &&
    Nat.ble (cells a u + cells b v) (2*r) && Nat.ble (cells b v + cells f w) (2*r)

def stride (r d a c p u v w m : Nat) :=
  if Nat.beq m 1 then single r d a c p u v w else
  Nat.ble 1 u && Nat.ble 1 v && Nat.ble 1 w && Nat.ble 1 p && Nat.ble 1 m &&
    Nat.ble (m*v) (a+m*w) && Nat.ble (m*u) (c+m*v) &&
    room (2*r) c p a u && fits (2*r) d a c u v w &&
    fits (2*r) d (a+m*w-m*v) (c+m*v-m*u) u v w

def scan (r t d s x : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a, c, p, l, mass, _ =>
    Nat.beq a s && Nat.ble (cells c p+s) (2*r) && Nat.ble (d+1) (c+s+x) &&
      Nat.ble (mass+s+1) (r*t*(l+1))
  | n+1, a, c, p, l, mass, z =>
    let u := z%1024
    let v := (z >>> 10)%1024
    let w := (z >>> 20)%1024
    let m := (z >>> 30)%1024
    stride r d a c p u v w m &&
      scan r t d s x n (a+m*w-m*v) (c+m*v-m*u) w (l+3*m) (mass+m*(d+v)) (z >>> 40)

def check (r t s x u v w n z : Nat) :=
  let d := t*(3*r-1)
  Nat.ble 2 r && Nat.ble 1 t && Nat.ble 1 s && Nat.ble s r && Nat.ble (2*x) d &&
    single r d x s 1 u v w &&
    scan r t d s x n (x+w-v) (s+v-u) w 3 (d+v) z

def data (r t z : Nat) := check r t (z%1024) ((z >>> 10)%1048576)
    ((z >>> 30)%1024) ((z >>> 40)%1024) ((z >>> 50)%1024) ((z >>> 60)%4096) (z >>> 72)

def band (r mask lo : Nat) (bank : Nat → Nat) : Nat → Bool
  | 0 => true
  | n+1 => (Nat.beq ((mask >>> (lo+n))%2) 0 || data r (lo+n) (bank (lo+n))) &&
      band r mask lo bank n

def Segment (r mask a b : Nat) :=
  ∀ t : Nat, a ≤ t → t < b → Ramp.hit mask t → ∃ z, data r t z = true

theorem interval (r mask lo n : Nat) (bank : Nat → Nat)
    (h : band r mask lo bank n = true) : Segment r mask lo (lo+n) := by
  induction n with
  | zero => intro t ht ht'; omega
  | succ n ih =>
    rw [band,Bool.and_eq_true] at h
    intro t ht ht' e
    by_cases he : t=lo+n
    · subst t
      refine ⟨bank (lo+n),?_⟩
      rcases Bool.or_eq_true_iff.mp h.1 with h0|h0
      · unfold Ramp.hit at e; rw [Nat.beq_eq] at h0; omega
      exact h0
    exact ih h.2 t ht (by omega) e

theorem join {r mask a b c : Nat} (x : Segment r mask a b) (y : Segment r mask b c) :
    Segment r mask a c := by
  intro t ht ht' e
  by_cases k : t < b
  · exact x t ht k e
  exact y t (by omega) ht' e

def BandSet (mask : Nat → Nat) (a b : Nat) :=
  ∀ r : Nat, a ≤ r → r < b → Segment r (mask r) 10 419

theorem one {mask : Nat → Nat} {r : Nat} (h : Segment r (mask r) 10 419) :
    BandSet mask r (r+1) := by
  intro i ha hb
  rw [show i=r by omega]
  exact h

theorem glue {mask : Nat → Nat} {a b c : Nat} (x : BandSet mask a b) (y : BandSet mask b c) :
    BandSet mask a c := by
  intro r ha hb
  by_cases k : r < b
  · exact x r ha k
  exact y r (by omega) hb

end E612.Odd.PathCode
