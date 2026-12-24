/-! Integer certificates for periods consisting of a decreasing first
coordinate and increasing third coordinate, followed by a constant run.
The half used for discovery need not be symmetric in this check. -/
namespace E612.Odd.Ramp

def cells (a u : Nat) := (a+u-1)/u

def step (r d v a c i j : Nat) : Bool :=
  let b := d+v-a-(c+j)
  let L := cells a (v-j)
  let R := cells (c+j) (v-i)
  let D := cells b v
  Nat.ble (i+1) v && Nat.ble (j+1) v && Nat.ble i a &&
    Nat.ble (v-j) a && Nat.ble (v-i) (c+j) && Nat.ble (a+(c+j)) d &&
    Nat.ble L r && Nat.ble R r && Nat.ble (L+D) (2*r) && Nat.ble (D+R) (2*r)

def scan (r d v s x : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, a, c, _ => Nat.beq a s && Nat.beq c x
  | n+1, a, c, z =>
    let i := z%1024
    let j := (z >>> 10)%1024
    step r d v a c i j && scan r d v s x n (a-i) (c+j) (z >>> 20)

def check (r t s x v q n m z : Nat) : Bool :=
  let d := t*(3*r-1)
  let f := x+m*(q-1)
  Nat.ble 2 r && Nat.ble 1 t && Nat.ble 1 s && Nat.ble s r &&
  Nat.ble 1 x && Nat.ble (2*x) d && Nat.ble 1 q && Nat.ble 1 m &&
  Nat.ble (f+s) d && Nat.ble d (s+(2*r-2)*q) && Nat.ble f ((2*r-s)*q) &&
  Nat.ble (d+1) ((2*r-s)*q+s+x) && Nat.ble (d+1) (f+s+x) &&
  Nat.ble (n*(d+v)+m*(d+q)+s+1) (r*t*(3*(n+m)+1)) &&
  scan r d v s x n x s z

def data (r t z : Nat) := check r t (z%1024) ((z >>> 10)%1048576)
    ((z >>> 30)%1024) ((z >>> 40)%1024) ((z >>> 50)%2048)
    ((z >>> 61)%4096) (z >>> 73)

def hit (mask t : Nat) := (mask >>> t)%2 = 1

def band (r mask lo : Nat) (bank : Nat → Nat) : Nat → Bool
  | 0 => true
  | n+1 => (Nat.beq ((mask >>> (lo+n))%2) 0 || data r (lo+n) (bank (lo+n))) &&
      band r mask lo bank n

def Segment (r mask a b : Nat) :=
  ∀ t : Nat, a ≤ t → t < b → hit mask t → ∃ z, data r t z = true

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
      · unfold hit at e; rw [Nat.beq_eq] at h0; omega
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

end E612.Odd.Ramp
