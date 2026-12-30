import Std
namespace E612.Junco
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r p q w k h l x y z a b u v : Int}

def pad (p q : Int) : Int := if q≤p then (p-q)*(q-1) else (q-p)*(p-1)
def atMost (r p x k : Int) := 1≤p ∧ 1≤x ∧ 1≤k ∧ 0≤p*k-x ∧ p*k-x<p
def compatible (r p q x y k h : Int) :=
  k+h≤2*r ∨ k+h=2*r+1 ∧ p≤(p*k-x)+(q*h-y) ∧ q≤(p*k-x)+(q*h-y)

theorem cushion (a0 : 0≤a) (b0 : 0≤b) (a1 : a<p) (b1 : b<q) (hp : 1≤p) (hq : 1≤q)
    (u0 : 1≤u) (ineq : pad p q+p*q*u≤q*a+p*b) :
    u=1 ∧ p≤a+b ∧ q≤a+b := by
  have g : 0≤pad p q := by
    unfold pad;split
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  have i : 0≤q*(p-1-a) := Int.mul_nonneg (by omega) (by omega)
  have j : 0≤p*(q-1-b) := Int.mul_nonneg (by omega) (by omega)
  have pq : 0≤p*q := Int.mul_nonneg (by omega) (by omega)
  have t : u=1 := by
    by_cases e : 2≤u
    · have :=Int.mul_nonneg pq (show 0≤u-2 by omega)
      grind
    omega
  subst u
  unfold pad at ineq
  split at ineq
  · have f : p≤a+b := by
      apply Classical.byContradiction;intro m
      have :=Int.mul_nonneg (show 0≤q by omega) (show 0≤p-1-a-b by omega)
      have :=Int.mul_nonneg (show 0≤p-q by omega) (show 0≤q-1-b by omega)
      grind
    omega
  · have f : q≤a+b := by
      apply Classical.byContradiction;intro m
      have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤q-1-a-b by omega)
      have :=Int.mul_nonneg (show 0≤q-p by omega) (show 0≤p-1-a by omega)
      grind
    omega

theorem weak (e : atMost r p x k) (f : atMost r q y h)
    (lim : q*x+p*y+pad p q≤2*r*p*q) : compatible r p q x y k h := by
  unfold compatible
  by_cases d : k+h≤2*r
  · exact Or.inl d
  have a:=cushion e.2.2.2.1 f.2.2.2.1 e.2.2.2.2 f.2.2.2.2 e.1 f.1
       (show 1≤k+h-2*r by omega) (by grind)
  right;omega

theorem strong (e : atMost r p x k) (f : atMost r q y h)
    (lim : q*(x+p-1)+p*y≤2*r*p*q) : k+h≤2*r := by
  apply Classical.byContradiction;intro t
  obtain ⟨hp,_,_,_,a⟩:=e
  obtain ⟨hq,_,_,_,b⟩:=f
  have :=Int.mul_nonneg (show 0≤q by omega) (show 0≤x+p-1-p*k by omega)
  have :=Int.mul_nonneg (show 0≤p by omega) (show 0≤y+q-1-q*h by omega)
  have :=Int.mul_nonneg (show 0≤p*q from Int.mul_nonneg (by omega) (by omega))
           (show 0≤k+h-2*r-1 by omega)
  grind

theorem quiet (e : atMost r p x k) (d : k+h≤2*r) : max 0 (x-(2*r-h)*p)=0 := by
  have :=Int.mul_nonneg (show 0≤p by exact Int.le_trans (by omega) e.1)
      (show 0≤2*r-h-k by omega)
  have :=e.2.2.2.1
  grind

theorem payment (e : atMost r p x k) (f : atMost r q y h) (c : compatible r p q x y k h) :
   max 0 (y-(2*r-k)*q)≤p*k-x ∧ max 0 (x-(2*r-h)*p)≤q*h-y ∧ h≤2*r ∧ k≤2*r := by
  have :=e.2.2.1;have :=f.2.2.1
  have :=e.2.2.2.1;have :=f.2.2.2.1
  rcases c with t|⟨t,a,b⟩
  · rw [quiet e t, quiet f (by omega)];omega
  have x0 : x-(2*r-h)*p=p-(p*k-x) := by
    have :=congrArg (fun u => p*u) t
    grind
  have y0 : y-(2*r-k)*q=q-(q*h-y) := by
    have :=congrArg (fun u => q*u) t
    grind
  omega
end E612.Junco
