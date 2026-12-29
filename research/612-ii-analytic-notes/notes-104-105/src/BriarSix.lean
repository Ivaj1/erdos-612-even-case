import LargeCounter
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}

structure Row (r d x y z u v w p q h f g s : Int) : Prop where
  rank : 2≤r
  pp : 1≤p
  pg : 1≤g
  xlo : x<r*p
  yhi : r*q<y
  zlo : z<r*h
  uhi : r*f<u
  vlo : v<r*g
  whi : r*s<w
  l : x+y+z=d+q
  a : y+z+u=d+h
  b : z+u+v=d+f
  c : u+v+w=d+g
  payZ : h+1≤f+(r*h-z)
  payV : g+1≤f+(r*g-v)

theorem front (a : Row r d x y z u v w p q h f g s) {δ : Int}
    (δ₀ : 0≤δ) (bad : p+h+g+δ≤q+f+s) :
    p+δ+1≤f ∧ g+δ+1≤q ∧ q+r*(δ+1)+2≤h ∧ f+r*(δ+1)+2≤h := by
  obtain ⟨hr,hp,hg,hx,hy,hz,hu,hv,hw,e₁,e₂,e₃,e₄,k,l⟩:=a
  have m:=Int.mul_le_mul_of_nonneg_left bad (show 0≤r by omega)
  simp only [Int.mul_add] at m
  have i : p+δ+1≤f := by
    by_cases j : f≤p+δ
    · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
      rw [Int.mul_add] at this;omega
    omega
  have j : g+δ+1≤q := by
    by_cases j : q≤g+δ
    · have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤g+δ-q by omega)
      grind
    omega
  have i' :=Int.mul_le_mul_of_nonneg_left i (show 0≤r by omega)
  have j' :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
  simp only [Int.mul_add,Int.mul_one] at i' j' ⊢
  omega

theorem threshold (a : Row r d x y z u v w p q h f g s) {δ : Int}
    (δ₀ : 0≤δ) (bad : p+h+g+δ≤q+f+s) :
    (δ+1)*r*r+(δ+5)*r≤d := by
  obtain ⟨i,j,l,_⟩:=front a δ₀ bad
  obtain ⟨hr,hp,hg,hx,hy,hz,hu,hv,hw,e₁,e₂,e₃,e₄,k,l'⟩:=a
  have m:=Int.mul_le_mul_of_nonneg_left bad (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤h-(δ+4+r*(δ+1)) by omega)
  have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤g-1 by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤p-1 by omega)
  grind

theorem six (a : Row r d x y z u v w p q h f g s)
    (small : d<2*r*r+6*r) : q+f+s≤p+h+g := by
  by_cases b : p+h+g+1≤q+f+s
  · have :=threshold a (by decide) b;grind
  omega

theorem strict (a : Row r d x y z u v w p q h f g s)
    (dom : p+h≤q) : q+f+s+1≤p+h+g := by
  have :=a.pp
  by_cases b : p+h+g≤q+f+s
  · have h₀:=(front a (δ:=0) (by decide) (by omega)).2.2.1
    have :=a.rank;rw [Int.zero_add, Int.mul_one] at h₀;omega
  omega

theorem five (hr : 2≤r) (ph : 0<h) (pq : 0<q) (pf : 0<f)
    (hx : x<r*p) (hy : r*q<y) (hu : r*f<u) (hv : v<r*g)
    (e₁ : x+y+z=d+q) (e₂ : y+z+u=d+h) (e₃ : z+u+v=d+f) :
    q+f+1≤p+h+g := by
  by_cases j : p+h+g≤q+f
  · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤h by omega)
    grind
  omega
end E612.Briar
