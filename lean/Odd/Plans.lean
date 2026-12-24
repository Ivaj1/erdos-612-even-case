import Odd.Runs

/-! Affine certificates. The two variables are the quotient and remainder
of r-R on division by L. All inequalities are checked at the two endpoints
of the remainder interval and in the unbounded quotient direction. -/
namespace E612.Odd.Stroke

structure Lin where
  b : ℤ
  m : ℤ
  h : ℤ
  deriving Repr

def N (u : ℕ) : Lin := ⟨u,0,0⟩

namespace Lin
instance : Add Lin := ⟨fun a b => ⟨a.b+b.b,a.m+b.m,a.h+b.h⟩⟩
instance : Sub Lin := ⟨fun a b => ⟨a.b-b.b,a.m-b.m,a.h-b.h⟩⟩
def times (a : Lin) (n : ℕ) : Lin := ⟨a.b*n,a.m*n,a.h*n⟩
def ev (x y : ℕ) (a : Lin) : ℤ := a.b + a.m*x + a.h*y
def nonneg (l : ℕ) (a : Lin) : Bool :=
  decide (0 ≤ a.b ∧ 0 ≤ a.m ∧ 0 ≤ a.b+a.h*(↑l-1))

variable {l x y : ℕ} {a b : Lin}
@[simp] theorem const (x y u : ℕ) : ev x y (N u) = u := by simp [ev,N]
@[simp] theorem add (x y : ℕ) (a b : Lin) : ev x y (a+b) = ev x y a + ev x y b := by
  change ev x y ⟨_,_,_⟩ = _
  unfold ev; ring
@[simp] theorem sub (x y : ℕ) (a b : Lin) : ev x y (a-b) = ev x y a - ev x y b := by
  change ev x y ⟨_,_,_⟩ = _
  unfold ev; ring
@[simp] theorem mul (x y : ℕ) (a : Lin) (u : ℕ) :
    ev x y (a.times u) = ev x y a * u := by
  unfold ev times; ring

def le (l : ℕ) (a b : Lin) := (b-a).nonneg l

theorem sound (x : ℕ) (hy : y < l) (h : le l a b = true) : ev x y a ≤ ev x y b := by
  suffices 0 ≤ ev x y (b-a) by simpa using this
  simp only [le,nonneg,decide_eq_true_eq] at h
  generalize b-a = f at *
  obtain ⟨h₁,h₂,h₃⟩ := h
  have := mul_nonneg h₂ (Int.natCast_nonneg x)
  unfold ev
  by_cases he : 0 ≤ f.h
  · have := mul_nonneg he (Int.natCast_nonneg y); omega
  · have := mul_le_mul_of_nonpos_left (by omega : (y:ℤ) ≤ (l:ℤ)-1) (by omega : f.h ≤ 0)
    omega
end Lin
open Lin

def space (l : ℕ) (k a : Lin) (u : ℕ) (b : Lin) (v : ℕ) :=
  le l (a.times v + b.times u + (N u).times v) ((k.times u).times v)

def point (l : ℕ) (k d : Lin) (u v w : ℕ) (a c : Lin) :=
  let b := d + N u - a - c
  let f := c + N v - N u
  le l (N u) a && le l (N v) b && le l (N w) f && le l (N 0) c &&
    space l k a u b v && space l k b v f w && space l k c w a u

variable {l x y k d u v w p : ℕ} {K D a c : Lin}
theorem space_sound (hy : y < l) (hk : ev x y K = k)
    (h : space l K a u c v = true) : Room k (ev x y a) u (ev x y c) v := by
  unfold space at h
  simpa [hk,Room] using sound x hy h

theorem point_sound (hy : y < l) (hk : ev x y K = k) (hd : ev x y D = d)
    (h : point l K D u v w a c = true) :
    Fit k d u v w (ev x y a) (ev x y c) := by
  simp only [point,Bool.and_eq_true,and_assoc] at h
  obtain ⟨ha,hb,hc,hd₀,g₁,g₂,g₃⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,space_sound hy hk g₃⟩
  · simpa using sound x hy ha
  · simpa [hd] using sound x hy hb
  · simpa using sound x hy hc
  · simpa using sound x hy hd₀
  · simpa [hd] using space_sound hy hk g₁
  · simpa [hd] using space_sound hy hk g₂

structure Stage where
  u : ℕ
  v : ℕ
  w : ℕ
  n : Lin
  deriving Repr

def shift (a n : Lin) (u v : ℕ) := a + n.times u - n.times v
theorem ev_shift (a n : Lin) {i : ℕ} (hn : ev x y n = i) :
    ev x y (shift a n u v) = move (ev x y a) u v i := by simp [shift,hn,move]; ring

def check (l t : ℕ) (k d s a₀ : Lin) :
    List Stage → ℕ → Lin → Lin → Lin → Bool
  | [], p, a, c, left =>
    le l a s && le l s a && le l (N 0) c && space l k c p s 1 &&
      le l (d + N 1) (c+s+a₀) && le l (N 1) left
  | ⟨u,v,w,n⟩::rest, p, a, c, left =>
    let a' := shift a n w v
    let c' := shift c n v u
    decide (0 < u ∧ 0 < v ∧ 0 < w) && le l (N 1) n && space l k c p a u &&
      point l k d u v w a c && point l k d u v w a' c' &&
      check l t k d s a₀ rest w a' c' (shift left n t v)

variable {s a₀ left : Lin} {r t S A : ℕ}
set_option maxHeartbeats 1000000 in
theorem check_sound (hy : y < l) (hk : ev x y K = k) (hd : ev x y D = d)
    (ht : d+t = 3*(r*t))
    (hs : ev x y s = S) (hs' : 2 ≤ S) (h₀ : ev x y a₀ = A)
    (st : List Stage) (hp : 0 < p) (h : check l t K D s a₀ st p a c left = true) :
    ∃ (e : Tile) (j z : ℕ), Line k d (tile (ev x y c) p) (ev x y a).toNat e S j z ∧
      3*st.length ≤ j ∧ At k d e (seam S) A ∧ (z:ℤ)+1 ≤ ev x y left + j*(↑(r*t:ℕ):ℤ) := by
  induction st generalizing p a c left with
  | nil =>
    simp only [check,Bool.and_eq_true,and_assoc] at h
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
    have ha : ev x y a = S := le_antisymm ((sound x hy h₁).trans_eq hs) (hs ▸ sound x hy h₂)
    have hc : 0 ≤ ev x y c := by simpa using sound x hy h₃
    have hq := space_sound hy hk h₄
    rw [hs] at hq
    have hq' := Room.pair hp (by decide : 0 < 1) hc (by omega) hq
    have eq : tile (↑S) 1 = seam S := by simp [tile,seam]
    rw [eq] at hq'
    have de := sound x hy h₅
    simp only [add,hd,hs,h₀,const] at de
    rw [ha,Int.toNat_natCast]
    refine ⟨_,0,0,.nil _ _,le_rfl,⟨show 0 < 1 by decide,show 1 ≤ S by omega,hq',?_⟩,?_⟩
    · simp only [tile,seam]; omega
    · simpa using sound x hy h₆
  | cons head rest ih =>
    obtain ⟨u,v,w,n⟩ := head
    simp only [check,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at h
    obtain ⟨hu,hv,hw,hn,hg,h₁,h₂,tail⟩ := h
    let i := (ev x y n).toNat
    have pos := sound x hy hn
    simp only [const] at pos
    have hn' : ev x y n = (i:ℤ) := by unfold i; omega
    have endfit := point_sound hy hk hd h₂
    rw [ev_shift a n hn',ev_shift c n hn'] at endfit
    have seg := run hu hv hw hp (by omega : 0 < i) (point_sound hy hk hd h₁)
      endfit (space_sound hy hk hg)
    obtain ⟨e,j,z,q,len,last,bound⟩ := ih hw tail
    rw [ev_shift a n hn',ev_shift c n hn'] at q
    refine ⟨e,3*i+j,i*(d+v)+z,seg.join q,by simp; omega,last,?_⟩
    have ht' : (d:ℤ)+t = 3*(↑(r*t:ℕ):ℤ) := by exact_mod_cast ht
    simp only [shift,sub,add,mul,hn'] at bound
    push_cast at ht' ⊢
    push_cast at bound
    linarith only [bound,congrArg (fun a : ℤ => (i:ℤ)*a) ht']

structure Plan where
  base : ℕ
  step : ℕ
  span : ℕ
  s : Lin
  rows : List Stage
  deriving Repr

def initial (s : Lin) : List Stage → Lin
  | [] => s
  | st::rest => shift (initial s rest) st.n st.v st.w

def valid (t : ℕ) (T : Plan) : Bool :=
  let R : Lin := ⟨T.base,T.step,1⟩
  let K := R.times 2
  let D := (R.times 3 - N 1).times t
  let a := initial T.s T.rows
  decide (0 < T.step ∧ 0 < T.rows.length) &&
    le T.span (N 2) T.s && le T.span (T.s + N 2) K &&
    le T.span (N 0) a && le T.span (a.times 2) D &&
    check T.span t K D T.s a T.rows 1 a T.s (R.times t - T.s)

theorem negative (T : Plan) (hr : 2 ≤ r) (ht : 0 < t)
    (hb : T.base ≤ r) (rem : (r-T.base)%T.step < T.span)
    (good : valid t T = true) : ¬Claim r (t*(3*r-1)) := by
  let R : Lin := ⟨T.base,T.step,1⟩
  let K := R.times 2
  let D := (R.times 3 - N 1).times t
  let a := initial T.s T.rows
  let x := (r-T.base)/T.step
  let y := (r-T.base)%T.step
  let d := t*(3*r-1)
  simp only [valid,Bool.and_eq_true,and_assoc,decide_eq_true_eq] at good
  obtain ⟨hl,hpos,s₁,s₂,a₁,a₂,h⟩ := good
  have hy : y < T.span := rem
  have hr' : ev x y R = r := by
    change (↑T.base:ℤ) + ↑T.step*x + 1*y = r
    rw [one_mul]; norm_cast
    have he : y+T.step*x = r-T.base := Nat.mod_add_div _ _
    omega
  have hk : ev x y K = 2*r := by simp [K,hr',mul_comm]
  have hd : ev x y D = d := by
    simp only [D,d,Lin.mul,Lin.sub,Lin.const,hr',Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ 3*r)]
    ring
  have hst : (2:ℤ) ≤ ev x y T.s := by simpa using sound x hy s₁
  have hat : 0 ≤ ev x y a := by simpa using sound x hy a₁
  let S := (ev x y T.s).toNat
  let A := (ev x y a).toNat
  have hs : ev x y T.s = S := by unfold S; omega
  have ha : ev x y a = A := by unfold A; omega
  have hss : S + 2 ≤ 2*r := by
    have h' : ev x y (T.s + N 2) ≤ ev x y K := sound x hy s₂
    simp only [add,const,hk,hs] at h'; omega
  have haa : 2*A ≤ d := by
    have h' : ev x y (a.times 2) ≤ ev x y D := sound x hy a₂
    simp only [mul,hd,ha] at h'; omega
  have bal : d+t = 3*(r*t) := by
    unfold d
    have e := congrArg (fun z => t*z) (Nat.sub_add_cancel (show 1 ≤ 3*r by omega))
    nlinarith only [e]
  obtain ⟨e,j,z,q,len,last,loss⟩ :=
    check_sound (a:=a) (c:=T.s) (left:=R.times t - T.s) hy hk hd bal hs
      (by omega) ha T.rows (p:=1) (by decide) h
  have eq : tile (ev x y T.s) 1 = seam S := rfl
  rw [eq] at q
  refine close hr ht rfl q (by omega) (by omega) hss haa last ?_
  simp only [sub,mul,hr',hs] at loss
  zify
  push_cast at loss ⊢
  linarith only [loss]

/-- A list of contiguous subintervals of one period. -/
def covers (t L : ℕ) : ℕ → ℕ → List Plan → Bool
  | b, stop, [] => decide (stop ≤ b)
  | b, stop, T::ts =>
    decide (T.base = b ∧ T.step = L) && valid t T &&
      covers t L (b + T.span) stop ts

theorem covered {b L stop rem : ℕ} (hr : 2 ≤ r) (ht : 0 < t)
    {ts : List Plan} (good : covers t L b stop ts = true)
    (hi : b ≤ rem) (hj : rem < stop) (hu : stop ≤ b + L)
    (hx : ∃ m, r = rem + L*m) : ¬Claim r (t*(3*r-1)) := by
  induction ts generalizing b with
  | nil => simp [covers] at good; omega
  | cons T ts ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨h₁,h₂⟩,hT⟩,tail⟩ := good
    by_cases e : b+T.span ≤ rem
    · exact ih tail e (by omega)
    obtain ⟨m,hm⟩ := hx
    refine negative T hr ht (by omega) ?_ hT
    rw [h₁,h₂,hm,show rem+L*m-b=rem-b+L*m by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : rem-b<L)]
    omega

structure Batch where
  first : ℕ
  period : ℕ
  plans : List Plan
  deriving Repr

def Batch.ok (t : ℕ) (b : Batch) :=
  decide (0 < b.period ∧ b.first ≤ 1024) &&
    covers t b.period b.first (b.first+b.period) b.plans

theorem Batch.sound {b : Batch} (hr : 2 ≤ r) (ht : 0 < t)
    (hb : b.first ≤ r) (h : b.ok t = true) : ¬Claim r (t*(3*r-1)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,_⟩,he⟩ := h
  refine covered (rem:=b.first+(r-b.first)%b.period) hr ht he (by omega)
    (by have := Nat.mod_lt (r-b.first) hl; omega) le_rfl ⟨(r-b.first)/b.period,?_⟩
  rw [Nat.add_assoc,Nat.mod_add_div]; omega

end E612.Odd.Stroke
