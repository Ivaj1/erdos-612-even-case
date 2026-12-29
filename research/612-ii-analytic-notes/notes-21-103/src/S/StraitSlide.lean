import StraitBox
namespace E612.Strait
set_option maxHeartbeats 3200000
def slide (x : Mat) (k i j : Nat) (u : Rat) := add (add x k j (-u)) i j u
def Rising (n m : Nat) (a : Mat) :=
  ∀ i, i<n → ∀ j, j<m → ∀ k, k<m → j<k → a i j ≤ a i k
def Last (n m : Nat) (x : Mat) (i j : Nat) :=
  ∀ k, k<n → i<k → ∀ l, l<m → j<l → x k l=0

variable {i j k l n m : Nat} {a b : Mat} {v w : Vec} {x : Mat} {u : Rat}

theorem canSlide (e : Feasible n m a b v w x)
    (lt : i<k) (kn : k<n) (jm : j<m) (pos : 0<x k j)
    (fin : Last n m x i j) (h : 0<u) (p : u≤x k j) :
    (∀ s, s<n → ∀ t, t<m → 0≤slide x k i j u s t) ∧ Chain n m (slide x k i j u) := by
  constructor
  · intro s sn t tm
    have := e.1 s sn t tm
    unfold slide add
    grind
  intro s sn f fn t tm g gm sf tg
  have := e.2.1 s sn f fn t tm g gm sf tg
  by_cases b : s=i ∧ t=j
  · have := fin f fn (by omega) g gm (by omega)
    unfold slide add;grind
  by_cases c : f=i ∧ g=j
  · have := e.2.1 s sn k kn t tm j jm (by omega) (by omega)
    unfold slide add;grind
  unfold slide add;grind

theorem rowMove (e : Feasible n m a b v w x)
    (lt : i<k) (jm : j<m) (h : 0<u) (f : 0≤a k j)
    (p : row m a x i+a i j*u≤v i) :
    ∀ s, s<n → row m a (slide x k i j u) s ≤ v s := by
  intro s sn
  have := e.2.2.1 s sn
  have := Rat.mul_nonneg f (show 0≤u by grind)
  unfold slide;rw [rowAdd _ _ _ _ _ _ jm,rowAdd _ _ _ _ _ _ jm]
  grind

theorem columnMove (e : Feasible n m a b v w x)
    (lt : i<k) (kn : k<n) (jm : j<m) (h : 0<u) (f : Rising m n b) :
    ∀ s, s<m → row n b (tr (slide x k i j u)) s ≤ w s := by
  intro s sm
  have a0 : i<n := by omega
  have := e.2.2.2 s sm
  have := Rat.mul_nonneg (show 0≤b j k-b j i by have := f j jm i a0 k kn lt; grind)
    (show 0≤u by grind)
  unfold slide;rw [trAdd,trAdd,rowAdd _ _ _ _ _ _ a0,rowAdd _ _ _ _ _ _ kn]
  grind

theorem strictMove (x : Mat) (lt : i<k) (kn : k<n) (jm : j<m) (h : 0<u) :
    total n m one (slide x k i j u)=total n m one x ∧
    total n m gain x<total n m gain (slide x k i j u) := by
  have a0 : i<n := by omega
  have := Rat.natCast_lt_natCast.mpr lt
  have q := Rat.mul_pos (show 0<(k:Rat)-i by grind) h
  unfold slide
  constructor
  · rw [totalAdd _ _ _ a0 jm,totalAdd _ _ _ kn jm]
    unfold one;grind
  rw [totalAdd _ _ _ a0 jm,totalAdd _ _ _ kn jm]
  unfold gain;grind
end E612.Strait
