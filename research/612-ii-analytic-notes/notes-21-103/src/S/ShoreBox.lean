import ShoreRule
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}

def pivot (r q A B C D : Int) := Window r B A (27*r-9+q-A-D) D C (B+q-D) q (C+q-A)

theorem fixed (s : Window r L x y z R p q w) : pivot r q x L R z := by
  have :=s.right;have :=s.left;have :=s.triple
  unfold pivot
  rwa [show 27*r-9+q-x-z=y by omega,show L+q-z=p by omega,show R+q-x=w by omega]

theorem criterion (hr : 16≤r) (hq : 14≤q)
    (ha : 1≤A) (hb : 1≤B) (hc : 1≤C) (hd : 1≤D)
    (u : sector r A B) (v : sector r C D) :
    pivot r q A B C D ↔ fit r q A D (B+q-D) ∧ fit r q D A (C+q-A) :=
  rule hr hq ha hd hb hc u v (by omega) (by omega) (by omega)

theorem dually (g : pivot r q A B C D) : pivot r q D C B A := fixed (invert g)

theorem lowerFirst (s : pivot r q A B C D) (hq : 14≤q)
    (ha : 1≤x) (hb : x≤A) :
    pivot r q x B C D := by
  have u := s.start
  unfold sector at u
  have h:=enough s.hr hq
  apply (criterion s.hr hq ha s.hL s.hR s.hz (by unfold sector;omega) s.finish).mpr
  exact ⟨better h s.hx ha hb s.hz s.hz (Int.le_refl _) (by omega) (own s),
    better h s.hz s.hz (by omega) s.hx ha (by omega) (by omega) (own (invert s))⟩

theorem lowerSecond (s : pivot r q A B C D) (hq : 14≤q)
    (ha : 1≤x) (hb : x≤B) (c : fit r q A D (x+q-D)) :
    pivot r q A x C D := by
  have u := s.start
  unfold sector at u
  apply (criterion s.hr hq s.hx ha s.hR s.hz (by unfold sector;omega) s.finish).mpr
  exact ⟨c,own (invert s)⟩

theorem jointly (s : pivot r q A B C D) (hq : 14≤q)
    (ha : 1≤x) (hb : x≤A) (hc : 1≤z) (hd : z≤D) :
    fit r q x z (B+q-z) := by
  exact better (enough s.hr hq) s.hx ha hb s.hz hc (by omega) (by omega) (own s)

theorem meet (s : pivot r q A B C D) (e : pivot r q x L R z) (hq : 14≤q) :
    pivot r q (min A x) (min B L) (min C R) (min D z) := by
  have u:=s.start;have v:=s.finish
  unfold sector at u v
  have := s.hx;have := s.hL;have := s.hR;have :=s.hz
  have := e.hx;have := e.hL;have := e.hR;have :=e.hz
  apply (criterion s.hr hq (by omega) (by omega) (by omega) (by omega)
    (by unfold sector;omega) (by unfold sector;omega)).mpr
  constructor
  · by_cases g : B≤L
    · rw [Int.min_eq_left g];exact jointly s hq (by omega) (by omega) (by omega) (by omega)
    rw [Int.min_eq_right (by omega : L≤B)];exact jointly e hq (by omega) (by omega) (by omega) (by omega)
  by_cases g : C≤R
  · rw [Int.min_eq_left g];exact jointly (dually s) hq (by omega) (by omega) (by omega) (by omega)
  rw [Int.min_eq_right (by omega : R≤C)];exact jointly (dually e) hq (by omega) (by omega) (by omega) (by omega)

theorem base (hr : 16≤r) (hq : 14≤q) (hz : 1≤z) : fit r q x z q := by
  have := enough hr hq;unfold fit;rw [Int.sub_self,Int.zero_mul];omega

theorem drop (hr : 16≤r) (hq : 14≤q) (hz : 1≤z) (hx : 1≤x)
    (b : z≤x+q-1) : fit r q z x (q-1) := by
  have g : 11≤H r q := by
    have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤2*r-1 by omega)
    unfold H;grind
  have u : z≤(H r q+x)*(q-1) := by
    have := Int.mul_nonneg (show 0≤x by omega) (show 0≤q-2 by omega)
    have := Int.mul_le_mul_of_nonneg_right g (show 0≤q-1 by omega)
    grind
  refine ⟨by omega,?_⟩
  rw [show q-(q-1)=1 by omega,Int.one_mul]
  exact top hz (by omega) u
end E612.Shore
