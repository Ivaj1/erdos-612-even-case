import BroadData
namespace E612.Large.Broad
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

def cap (H : Int) : Pt := ⟨H,1,H⟩

theorem capPort (s : Data r τ n P p H C e) (x : Int) :
    Port r τ H x (cap H) := by
  have := s.rank;have := s.seam;have := largeD s
  unfold Port Good cap
  simp;omega

theorem close (s : Data r τ n P p H C e)
    (f : Walk r τ a H H b m) (t : a+b+H=τ*(3*r-1)+1) (z : 1-τ+m<0) :
    Failure r τ := by
  obtain ⟨X,Y,hx,hy,g⟩ := f
  have cx := capPort s a;have cy := capPort s b
  have l := exactEdge cx.2.1 hy.2.1 hx.2.1 (cy.bond hy) (cx.bond hx) (by
    rw [hx.1,hy.1];change b+H+a=τ*(3*r-1)+1;omega)
  exact ((Segment.one l).join (g _ _ cx cy)).closed z

theorem count (hx : 1≤x) (hp : 1≤p) (b : x≤a*p) : num x p≤a := by
  have h := (ceil_spec hx hp).2.1
  by_cases k : a<num x p
  · have := Int.mul_le_mul_of_nonneg_right (show a≤num x p-1 by omega) (show 0≤p by omega)
    omega
  omega

theorem edgeBounds (s : Data r τ n P p H C e)
    (lo : H+n*P+C+(P-1)≤x) (hi : x≤r*P) :
    1≤x ∧ x≤2*(τ*(3*r-1)) ∧ x≤(2*r-2)*P ∧
    1≤τ*(3*r-1)+P-H-x ∧ τ*(3*r-1)+P-H-x≤2*(τ*(3*r-1)) ∧
    τ*(3*r-1)+P-H-x≤(2*r-2)*P ∧ τ*(3*r-1)+P-H≤2*r*P := by
  have := s.seam; have := s.rank;have := s.res
  have := bounds s; have := largeD s;have := s.rem;have := s.rangeE
  have := Int.mul_nonneg (show 0≤n-1 by omega) (show 0≤P-2 by omega)
  have := Int.mul_nonneg (show 0≤r-2 by omega) (show 0≤P-3 by omega)
  grind
end E612.Large.Broad
