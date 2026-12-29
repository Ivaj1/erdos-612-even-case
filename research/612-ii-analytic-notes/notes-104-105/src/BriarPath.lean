import BriarSix
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem twice (a : Row r d x y z u v w p q h f g s)
    (dom : p+h≤q) : q+f+s+2≤p+h+g := by
  obtain ⟨hr,hp,hg,hx,hy,hz,hu,hv,hw,e₁,e₂,e₃,e₄,k,l⟩:=a
  have i : f<p := by
    by_cases j : p≤f
    · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
      omega
    omega
  have j : q+s<h+g := by
    by_cases j : h+g≤q+s
    · have :=Int.mul_le_mul_of_nonneg_left j (show 0≤r by omega)
      simp only [Int.mul_add] at this;omega
    omega
  omega

theorem paid {m : Int} (hf : 0<f) (hh : 0<h) (hu : r*f<u)
    (size : u≤m*f) (pay : u+(z-(2*r-m)*h)≤m*f) (hz : z<r*h) :
    h+1≤f+(r*h-z) := by
  have a : r+1≤m := by
    by_cases b : m≤r
    · have :=Int.mul_le_mul_of_nonneg_right b (show 0≤f by omega);omega
    omega
  by_cases b : h≤f
  · omega
  have :=Int.mul_nonneg (show 0≤m-r-1 by omega) (show 0≤h-f by omega)
  grind

structure Fit (r d : Int) (H L A X : Seq) (k : Nat) : Prop extends Chain r d H L A X k where
  posX : ∀ j, j≤k → 1≤X j
  state : ∀ j, j<k → ∃ m, Contact r (X j) (A j) (X (j+1)) (L j) (H j) (L (j+1)) m

theorem middle (a : Fit r d H L A X k) (len : i<k) :
    L i+1≤H i+(r*L i-X i) ∧ L (i+1)+1≤H i+(r*L (i+1)-X (i+1)) := by
  obtain ⟨m,_,l,_,p⟩:=a.state i len
  have h₁ : 0<H i:=a.hi i len
  exact ⟨paid h₁ (a.lo i (by omega)) (a.pos i len) l (by omega) (a.neg i (by omega)),
    paid h₁ (a.lo (i+1) len) (a.pos i len) l (by omega) (a.neg (i+1) len)⟩

theorem read (a : Fit r d H L A X k) (len : i+3≤k) :
    Row r d (X i) (A i) (X (i+1)) (A (i+1)) (X (i+2)) (A (i+2))
      (L i) (H i) (L (i+1)) (H (i+1)) (L (i+2)) (H (i+2)) :=
  ⟨a.rank,a.lo i (by omega),a.lo (i+2) (by omega),a.neg i (by omega),a.pos i (by omega),
    a.neg (i+1) (by omega),a.pos (i+1) (by omega),a.neg (i+2) (by omega),a.pos (i+2) len,
    a.odd i (by omega),a.even i (by omega),a.odd (i+1) (by omega),a.even (i+1) (by omega),
    (middle a (i:=i+1) (by omega)).1,(middle a (i:=i+1) (by omega)).2⟩

theorem rear (a : Fit r d H L A X k) (len : i+3≤k) :
    Row r d (X (i+3)) (A (i+2)) (X (i+2)) (A (i+1)) (X (i+1)) (A i)
      (L (i+3)) (H (i+2)) (L (i+2)) (H (i+1)) (L (i+1)) (H i) := by
  have e₁:=a.odd (i+2) (by omega)
  have e₂:=a.even (i+1) (by omega)
  have e₃:=a.odd (i+1) (by omega)
  have e₄:=a.even i (by omega)
  rw [show i+2+1=i+3 by omega] at e₁
  rw [show i+1+1=i+2 by omega] at e₂ e₃
  exact ⟨a.rank,a.lo _ len,a.lo _ (by omega),a.neg _ len,a.pos _ len,a.neg _ (by omega),
    a.pos _ (by omega),a.neg _ (by omega),a.pos _ (by omega),by omega,by omega,by omega,
    by omega,(middle a (i:=i+1) (by omega)).2,(middle a (i:=i+1) (by omega)).1⟩
end E612.Briar
