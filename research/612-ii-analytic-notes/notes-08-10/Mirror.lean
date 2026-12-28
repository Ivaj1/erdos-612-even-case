import Lanes
/-! An exterior that conflicts with every width-separable price. -/
namespace E612.Obstruction
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false
variable {r k t a b c q p w x z i j M : Int} {F : Int → Int}

def X (r t b i : Int) := 27*r-8-1554*t-12*i+min i b
def Y (t i : Int) := 1429*t+13+13*i
def S (t b i : Int) := 125*t-i-min i b
def label (i b : Int) := if i<b then (12:Int) else 13

structure Params (r t k b : Int) : Prop where
  size : Scale r t
  mid : 25*k-b=27*r-8-2983*t
  lo : 19*t-24≤b
  hi : b≤19*t
  sm : t=1 → k=97

theorem choose (h : Scale r t) : ∃ k b, Params r t k b := by
  let k := (27*r-8-2964*t)/25
  let b := 25*k-27*r+8+2983*t
  refine ⟨k,b,h,?_,?_,?_,?_⟩ <;> unfold Scale at h <;> dsimp only [b,k] <;> omega

theorem sizes (h : Params r t k b) :
    0<b ∧ b<k ∧ k-b-4<80*t ∧ 1≤t ∧ 16≤r ∧ 1≤S t b k ∧
    2858*t≤15*r-21 ∧ 250*t≤15*r-21 ∧ 3*(1554*t)≤25*r-50 ∧ 15540*t≤81*r+109 := by
  rcases h with ⟨h,e,f,g,y⟩
  unfold Scale at h
  unfold S
  omega

theorem ends (h : Params r t k b) :
    1429*t+S t b 0+X r t b 0=27*r-8 ∧
    S t b k+2*Y t (k-1)=27*r-8 ∧
    1≤1429*t-14 ∧ 1≤27*r-9+15-1554*t-5 ∧
    125*t+5+cnt (27*r-9+15-1554*t-5) 15 ≤ 2*r ∧
    cnt (1429*t) 10+cnt (27*r-9+15-1554*t-5) 15≤2*r ∧
    cnt (1429*t) 10+125*t≤2*r ∧
    3*(27*r-9+15-1554*t-5)≥56*r+56 ∧
    10*(27*r-9+15-1554*t-5)>189*r-90 := by
  have := sizes h
  have e := h.mid
  unfold X Y S cnt
  rcases h.size with h|h <;> omega

theorem links (h : Params r t k b) (hi : 0≤i) (ie : i<k) :
    S t b i+X r t b i+Y t i=27*r-9+14 ∧
    X r t b i+Y t i+S t b (i+1)=27*r-9+label i b ∧
    Y t i+S t b (i+1)+X r t b (i+1)=27*r-8 ∧
    1≤S t b i ∧ 1≤S t b (i+1) ∧ 1≤X r t b i ∧ 1≤Y t i ∧
    S t b i+cnt (X r t b i) 14≤2*r ∧
    cnt (X r t b i) 14+cnt (Y t i) (label i b)≤2*r ∧
    cnt (Y t i) (label i b)+S t b (i+1)≤2*r := by
  have e := h.mid; have l := h.lo; have f := h.hi; have ss := h.sm
  unfold S X Y cnt label
  by_cases w : i<b
  · rw [ite_eq_left w,show min i b=i by omega,show min (i+1) b=i+1 by omega]
    rcases h.size with v|v <;> omega
  rw [ite_eq_right w,show min i b=b by omega,show min (i+1) b=b by omega]
  rcases h.size with v|v <;> omega

theorem outside (h : Params r t k b) :
    3*(125*t-9*r+9*k-b)-2*(125*t-1429*t)=2*(k-b-4) := by
  have := h.mid
  omega

def OuterLaw (F : Int → Int) (M t k b : Int) :=
  2*(F (1429*t)-F (125*t))≤2*(k-b-4)*M

theorem conflict (h : Params r t k b) (hm : 0<M) (law : InnerLaw F r M)
    (pay : OuterLaw F M t k b) : False := by
  have g := lanes h.size law
  have v := (sizes h).2.2.1
  have := Int.mul_pos (show 0<80*t-(k-b-4) by omega) hm
  unfold OuterLaw at pay
  grind

theorem large (hr : 19801≤r) (hm : 0<M) (law : InnerLaw F r M) :
    ∃ t k b, Params r t k b ∧ ¬OuterLaw F M t k b := by
  let t := (r+199)/200
  have h : Scale r t := .inr (by unfold t; omega)
  obtain ⟨k,b,z⟩ := choose h
  exact ⟨t,k,b,z,conflict z hm law⟩
end E612.Obstruction
