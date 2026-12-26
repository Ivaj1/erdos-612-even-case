import Odd.GullyWords

/-! An adjustable bound per direction and reflection across the two
coordinates. The original Strip.Smooth is one allowed choice.
The diagonal can be charged separately from the two surplus lengths. -/
namespace E612.Odd.Cross.Strip.Slab.Gully
open Fixed
set_option maxHeartbeats 3000000
structure Rates where
  A : ℚ
  B : ℚ
  C : ℚ

def standard : Rates := ⟨85,43,23⟩

def rate (u : Rates) (p q w : ℕ) : ℚ :=
  let n := min (q-p) (q-w)
  u.A*(((p-q)+(w-q):ℕ):ℚ)+u.B*((((q-p)-n)+((q-w)-n):ℕ):ℚ)+u.C*n

structure Control (u : Rates) (G : ℕ → ℕ → ℚ) : Prop where
  hor : ∀ {i j}, 0 < i → 0 < j →
    -u.B ≤ 100*(G (i+1) j-G i j) ∧ 100*(G (i+1) j-G i j) ≤ u.A
  ver : ∀ {i j}, 0 < i → 0 < j →
    -u.B ≤ 100*(G i j-G i (j+1)) ∧ 100*(G i j-G i (j+1)) ≤ u.A
  diag : ∀ {i j}, 0 < i → 0 < j → 100*(G i (j+1)-G (i+1) j) ≤ u.C

variable {u : Rates} {x L z R p q w a b l h : ℕ} {G : ℕ → ℕ → ℚ}
theorem standard_control (g : Smooth G) : Control standard G :=
  ⟨g.hor,g.ver,g.diag⟩

theorem Control.smooth (s : Control standard G) : Smooth G :=
  ⟨s.hor,s.ver,s.diag⟩

section
variable (s : Control u G)
include s
theorem Control.right (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    -u.B*n ≤ 100*(G (x+n) L-G x L) ∧ 100*(G (x+n) L-G x L) ≤ u.A*n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    have b := s.hor (show 0<x+k by omega) hL
    constructor <;> linarith

theorem Control.up (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    -u.B*n ≤ 100*(G x L-G x (L+n)) ∧ 100*(G x L-G x (L+n)) ≤ u.A*n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    have b := s.ver hx (show 0<L+k by omega)
    constructor <;> linarith

theorem Control.slant (hx : 0 < x) (hL : 0 < L) (n : ℕ) :
    100*(G x (L+n)-G (x+n) L) ≤ u.C*n := by
  induction n generalizing L with
  | zero => simp
  | succ k ih =>
    rw [show L+(k+1)=L+1+k by omega,← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih (show 0<L+1 by omega),s.diag (show 0<x+k by omega) hL]

theorem Control.jump (live : 0 < L ∧ 0 < x ∧ 0 < z ∧ 0 < R)
    (le : L+q=z+p) (ri : R+q=x+w) :
    100*(G R z-G x L) ≤ rate u p q w := by
  obtain ⟨hl,hx,hz,hr⟩ := live
  let n := min (q-p) (q-w)
  have ex : R+n+((q-w)-n)=x+(w-q) := by unfold n;omega
  have ez : L+n+((q-p)-n)=z+(p-q) := by unfold n;omega
  have t := s.slant hr hl n
  have b := (s.right (show 0<R+n by omega) hl ((q-w)-n)).1
  have c := (s.up hr (show 0<L+n by omega) ((q-p)-n)).1
  rw [ex] at b
  rw [ez] at c
  unfold rate
  dsimp only
  simp only [Nat.cast_add]
  linarith only [b,c,t,(s.right hx hl (w-q)).2,(s.up hr hz (p-q)).2]

end

def average (G : ℕ → ℕ → ℚ) (x z : ℕ) := (G x z-G z x)/2
theorem avg_swap (G : ℕ → ℕ → ℚ) (x z : ℕ) : average G x z = -average G z x := by
  unfold average;ring

theorem Control.avg (s : Control u G) : Control u (average G) := by
  constructor
  · intro i j a b
    unfold average
    constructor <;> linarith only [s.hor a b,s.ver b a]
  · intro i j a b
    unfold average
    constructor <;> linarith only [s.ver a b,s.hor b a]
  · intro i j a b
    unfold average
    linarith only [s.diag a b,s.diag b a]

theorem den_swap (a b x z q : ℕ) : den a b z x q=den a b x z q := by
  unfold den;dsimp only;omega

theorem average_block (k : Block a b G) : Block a b (average G) := by
  refine ⟨(standard_control k.toSmooth).avg.smooth,?_,?_⟩
  · intro x z
    have flipR : reach a (degree a) z x = reach a (degree a) x z := by
      unfold reach
      rw [show 14*(a:ℚ)-9-z-x=14*(a:ℚ)-9-x-z by ring,
        show ((degree a:ℚ)-2*z-x)/2=((degree a:ℚ)-x-2*z)/2 by ring,
        show ((degree a:ℚ)-z-2*x)/2=((degree a:ℚ)-2*x-z)/2 by ring,min_comm]
      simp [min_comm]
    have m := k.size z x
    rw [flipR] at m
    unfold average
    rw [abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)]
    linarith only [m,k.size x z,abs_sub (G x z) (G z x)]
  intro x z q p w xp zp ql qh pos
  dsimp only
  intro le ri pb wb eq ll rr
  have l := k.front xp zp ql qh pos le ri pb wb eq ll rr
  have r := k.front zp xp ql qh ((den_swap a b x z q).symm ▸ pos)
    (p:=w) (w:=p) (by rw [den_swap];exact ri) (by rw [den_swap];exact le) wb pb
    (by rw [den_swap];omega) rr ll
  unfold Paid at l r ⊢
  unfold average
  linarith only [l,r]

theorem swap_schedule (s : Scheduled a b p q w) : Scheduled a b w q p := by
  refine ⟨s.lo,s.hi,s.wp,s.pp,s.wb,s.pb,fun h => (s.short h).symm,?_,?_⟩
  · rw [Nat.add_comm];exact s.sum
  have e : cap w q p=cap p q w := by unfold cap;omega
  unfold cheap
  rw [e,show w+q+p=p+q+w by omega]
  exact s.hard

theorem swap_slot (v : Slot a b p q w x z) : Slot a b w q p z x := by
  have d := den_swap a b x z q
  have f : firstD a b w q p = firstD a b p q w := by unfold firstD;rw [Nat.add_comm w p]
  have g : lastD a b w q p = lastD a b p q w := by
    unfold lastD ceiling
    rw [Nat.add_comm w p,max_comm w p]
  refine ⟨v.zp,v.xp,v.zb,v.xb,v.zl,v.zh,v.xl,v.xh,?_,?_,?_,v.rhs,v.lhs,?_,?_,v.rr,v.ll⟩
  · rw [d];exact v.pos
  · rw [d,f];exact v.dl
  · rw [d,g];exact v.dh
  · rw [d];exact v.right
  · rw [d];exact v.left

theorem swap_tight (v : Tight a b p q w x z) : Tight a b w q p z x := by
  intro gt
  rw [den_swap]
  exact (v (by omega)).symm

/-- A row only needs the half with larger p, breaking ties on x. -/
def stopAt (p w z h : ℕ) := if p=w then min z h else h

structure HalfPlan (a b : ℕ) (u : Rates) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  ctrl : Control u G
  anti : ∀ i j, G i j = -G j i
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  plans : ∀ {p q w z l h}, Scheduled a b p q w → w≤p →
    100*budget a p q w < rate u p q w →
    Edges a b p q w z l h → l≤ stopAt p w z h →
    ∃ words, Covers G p q w z (budget a p q w) (stopAt p w z h) l (decode a l words)

theorem HalfPlan.forward (j : HalfPlan a b u G)
    (t : Scheduled a b p q w) (v : Slot a b p q w x z) (k : Tight a b p q w x z)
    (le : w≤p) (tie : p=w → x≤z) :
    changeAt G p q w x z ≤ budget a p q w := by
  by_cases easy : rate u p q w ≤ 100*budget a p q w
  · have li := v.lhs
    have ri := v.rhs
    have side := j.ctrl.jump (p:=p) (q:=q) (w:=w) (L:=z+p-q) (R:=x+w-q)
      ⟨by omega,v.xp,v.zp,by omega⟩ (by omega) (by omega)
    unfold changeAt;linarith only [side,easy]
  have active : Active a b p q w x z := ⟨v,k⟩
  obtain ⟨l,h,e⟩ := endpoints active
  obtain ⟨xl,xh⟩ := e.mem.mp active
  have cut : x≤ stopAt p w z h := by unfold stopAt;split <;> omega
  obtain ⟨_,c⟩ := j.plans t le (lt_of_not_ge easy) e (xl.trans cut)
  exact c.bound j.toSmooth xl cut

theorem HalfPlan.block (j : HalfPlan a b u G) (ha : 193≤a) (ab : a≤b) :
    Block a b G := by
  apply (leaders_iff ha ab).mpr
  refine ⟨j.toSmooth,j.size,?_⟩
  intro p q w x z t v k _
  apply (paid_iff (by omega)).mpr
  by_cases side : w<p ∨ p=w ∧ x≤z
  · exact j.forward t v k (by omega) (by omega)
  have f := j.forward (swap_schedule t) (swap_slot v) (swap_tight k) (by omega) (by omega)
  unfold changeAt budget at f ⊢
  rw [j.anti (x+w-q) z,j.anti x (z+p-q)]
  linarith only [f]

theorem HalfPlan.claim {r d : ℕ} (j : HalfPlan a b u G) (ha : 193≤a)
    (lo : a≤r) (hi : r≤b) (hd : d=9*(3*r-1)) : Claim r d :=
  (j.block ha (lo.trans hi)).claim ha lo hi hd

theorem half_iff (ha : 193≤a) (ab : a≤b) :
    (∃ G, Block a b G ∧ Control u G) ↔ ∃ G, HalfPlan a b u G := by
  constructor
  · rintro ⟨G,g,c⟩
    have f := average_block g
    refine ⟨average G,f.toSmooth,c.avg,avg_swap G,f.size,?_⟩
    intro p q w z l h s _ _ e _
    apply unitWords
    intro x xl xh
    have right : x≤h := by unfold stopAt at xh;split at xh <;> omega
    exact (paid_iff (by omega)).mp (slot_paid f s (e.mem.mpr ⟨xl,right⟩).1)
  rintro ⟨G,j⟩
  exact ⟨G,j.block ha ab,j.ctrl⟩

theorem some_half_iff (ha : 193≤a) (ab : a≤b) :
    (∃ G, Block a b G) ↔ ∃ u G, HalfPlan a b u G := by
  constructor
  · rintro ⟨G,g⟩
    exact ⟨standard,(half_iff ha ab).mp ⟨G,g,standard_control g.toSmooth⟩⟩
  rintro ⟨_,G,j⟩
  exact ⟨G,j.block ha ab⟩

end E612.Odd.Cross.Strip.Slab.Gully
