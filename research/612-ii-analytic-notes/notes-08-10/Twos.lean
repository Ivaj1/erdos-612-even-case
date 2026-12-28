import HalfCore
/-! A direct proof for multiples one and two, with no enumeration of cycles. -/
namespace E612.Twos
open HalfCore
set_option maxHeartbeats 2700000
set_option linter.unusedVariables false
variable {r p q w x y z Z t : Int} {u a : Seq} {j n : Nat}

theorem guard (hr : 2≤r) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z) (hq : 1≤q)
    (hw : 1≤w) (e : x+y+z=6*r-2+q) (l : x*q+y≤2*r*q)
    (v : y*w+z*q≤2*r*q*w) (small : w≤2) : 4≤q := by
  have h : y≤2*r*q := by
    have := Int.mul_pos (show 0<x by omega) (show 0<q by omega)
    omega
  have := Int.mul_nonneg (show 0≤2-w by omega) (show 0≤2*r*q-y by omega)
  have t := congrArg (fun s : Int => s*q) e
  have f : (q-3)*y≥q*(q-2) := by grind
  by_cases b : q<4
  · rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl <;> omega
  omega

theorem twin (hr : 2≤r) (hy : 1≤y) (hw : 1≤w)
    (e : x+y+z=6*r-1) (l : x+2*y≤4*r) (v : 2*y+z≤4*r)
    (d : y+z+Z=6*r) (g : z*w+2*Z≤2*r*2*w) : 4≤w := by
  by_cases h : w≤3
  · have := Int.mul_nonneg (show 0≤3-w by omega) (show 0≤4*r-z by omega)
    grind
  omega

def send (u : Seq) (j : Nat) :=
  if (u j=1 ∧ u (j+1)=1 ∧ u (j+2)=3) ∨
     (u j=2 ∧ u (j+1)=1 ∧ u (j+2)=2) then (1:Int) else 0

def backClaim (u : Seq) (j : Nat) :=
  if u j=3 ∧ u (j+1)=1 ∧ u (j+2)=1 then (1:Int) else 0

structure Period (r t : Int) (a u : Seq) (n : Nat) : Prop extends Scalar r (t*(3*r-1)) n a u where
  posA : ∀ i, 1≤a i

theorem near (s : Period r 2 a u n) (j : Nat) :
    (u j=1 → u (j+2)≤2 → 4≤u (j+1)) ∧
    (u (j+2)=1 → u j≤2 → 4≤u (j+1)) := by
  have h := s.triple j
  have p := s.pair j; have w := s.pair (j+1)
  rw [show j+1+1=j+2 by omega] at w
  constructor
  · intro e
    exact guard s.hr (s.posA j) (s.posA (j+1)) (s.posA (j+2)) (s.hu (j+1))
      (s.hu (j+2)) (by omega) (by rw [e] at p; grind) w
  intro e
  exact guard s.hr (s.posA (j+2)) (s.posA (j+1)) (s.posA j) (s.hu (j+1))
    (s.hu j) (by omega) (by rw [e] at w; grind) (by grind)

theorem outgoing (s : Period r 2 a u n) (j : Nat)
    (e : u j=2) (p : u (j+1)=1) (q : u (j+2)=2) : 4≤u (j+3) := by
  have h := s.triple j; have k := s.triple (j+1)
  have b := s.pair j; have c := s.pair (j+1); have z := s.pair (j+2)
  simp only [Nat.add_assoc,Nat.reduceAdd,e,p,q] at h k b c z
  exact twin (x:=a j) (y:=a (j+1)) (z:=a (j+2)) (Z:=a (j+3))
    s.hr (s.posA (j+1)) (s.hu (j+3)) (by omega) (by grind) (by grind) (by omega) (by grind)

theorem rent (s : Period r 2 a u n) (j : Nat) :
    6+send u j+backClaim u (j+2) ≤
      u (j+1)+u (j+2)+u (j+3)+send u (j+1)+backClaim u (j+1) := by
  have t := near s (j+1)
  have w := outgoing s j
  have := s.hu j; have := s.hu (j+1); have := s.hu (j+2)
  have := s.hu (j+3); have := s.hu (j+4)
  unfold send backClaim
  simp only [Nat.add_assoc,Nat.reduceAdd] at t ⊢
  split <;> split <;> split <;> split <;> omega

theorem combine (s : Period r 2 a u n) : 2*n≤total u 0 n := by
  have loop (i j : Nat) : 6*(i:Int)+total (send u) j i+total (backClaim u) (j+2) i≤
      total u (j+1) i+total u (j+2) i+total u (j+3) i+
      total (send u) (j+1) i+total (backClaim u) (j+1) i := by
    induction i generalizing j with
    | zero => simp [total]
    | succ i ih =>
      have f := ih (j+1); have g := rent s j
      simp only [total,Nat.add_assoc,Nat.reduceAdd] at f g ⊢
      omega
  have sh (i j : Nat) : u (i+n+j)=u (i+j) := by rw [show i+n+j=i+j+n by omega,s.pu]
  have a : per n (send u) := by intro i; unfold send; rw [s.pu,sh,sh]
  have b : per n (backClaim u) := by intro i; unfold backClaim; rw [s.pu,sh,sh]
  have := loop n 0
  rw [around s.pu,around s.pu (0+2),around s.pu (0+3),
      around a (0+1),around b (0+1),around b (0+2)] at this
  omega

theorem small (s : Period r t a u n) (l : 1≤t) (h : t≤2) : r*t*n≤total a 0 n := by
  have f : t*n≤total u 0 n := by
    by_cases e : t=2
    · subst t; exact combine s
    have w (i j : Nat) : (i:Int)≤total u j i := by
      induction i generalizing j with
      | zero => simp [total]
      | succ i ih => rw [total]; have := ih (j+1); have := s.hu j; omega
    rw [show t=1 by omega]; have := w n 0; omega
  have g (i j : Nat) :
      total a j i+total a (j+1) i+total a (j+2) i=i*(t*(3*r-1))+total u (j+1) i := by
    induction i generalizing j with
    | zero => simp [total]
    | succ i ih =>
      have := ih (j+1); have := s.triple j
      rw [show ((i+1:Nat):Int)=(i:Int)+1 by omega]
      simp only [total,Nat.add_assoc,Nat.reduceAdd] at *
      grind
  have := g n 0
  rw [around s.pa (0+1),around s.pa (0+2),around s.pu] at this
  grind
end E612.Twos
