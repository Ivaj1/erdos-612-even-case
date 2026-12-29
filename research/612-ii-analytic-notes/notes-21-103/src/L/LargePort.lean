import LargeScan
namespace E612.Large

theorem Good.short {r τ X} (h : Good r τ X) : X.k ≤ X.a := by
  unfold Good at h
  have e := Int.mul_nonneg (show 0 ≤ X.k-1 by omega) (show 0 ≤ X.u-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at e
  omega

theorem Good.zero {r τ X L} (h : Good r τ L) (e : X.k + L.k ≤ 2*r) : tax r X L = 0 := by
  unfold tax
  unfold Good at h
  have t := Int.mul_le_mul_of_nonneg_right (show L.k ≤ 2*r-X.k by omega)
    (show 0 ≤ L.u by omega)
  omega

def Port (r τ A B : Int) (X : Pt) : Prop :=
  X.a=A ∧ Good r τ X ∧ (X.k≤r ∨ (B≤2 ∧ X.k≤2*r-2))

theorem Port.bond {r τ A B X L} (f : Port r τ A B X) (g : Port r τ B A L) : X.k+L.k≤2*r := by
  have e := f.2.1.short
  have d := g.2.1.short
  unfold Port at f g
  omega

theorem Port.zero {r τ A B X L} (f : Port r τ A B X) (g : Port r τ B A L) :
    tax r X L = 0 := Good.zero g.2.1 (f.bond g)

def Walk (r τ A B R Z s : Int) : Prop :=
  ∃ X Y, Port r τ A B X ∧ Port r τ Z R Y ∧
    ∀ L T, Port r τ B A L → Port r τ R Z T → Segment r τ L X Y T s

theorem Walk.join {r τ A B R Z R' Z' s t} (f : Walk r τ A B R Z s) (g : Walk r τ R Z R' Z' t) :
    Walk r τ A B R' Z' (s+t) := by
  obtain ⟨X,Y,hx,hy,e⟩ := f
  obtain ⟨U,V,hu,hv,d⟩ := g
  exact ⟨X,V,hx,hv,fun L T hl ht => (e L U hl hu).join (d Y T hy ht)⟩

theorem Walk.rev {r τ A B R Z s} (f : Walk r τ A B R Z s) : Walk r τ Z R B A s := by
  obtain ⟨X,Y,hx,hy,e⟩ := f
  exact ⟨Y,X,hy,hx,fun L T hl ht => (e T L ht hl).rev⟩


def num (x p : Int) := (x-1)/p+1

theorem ceil_spec {x p : Int} (hx : 1≤x) (hp : 1≤p) :
    1 ≤ num x p ∧ (num x p-1)*p<x ∧ x≤num x p*p ∧ num x p*p≤x+p-1 := by
  have e := Int.emod_add_ediv_mul (x-1) p
  have k := Int.emod_nonneg (x-1) (show p≠0 by omega)
  have t := Int.emod_lt_of_pos (x-1) (show 0<p by omega)
  have v := Int.ediv_nonneg (show 0≤x-1 by omega) (show 0≤p by omega)
  unfold num
  simp only [Int.add_sub_cancel,Int.add_mul,Int.one_mul]
  omega

theorem basic {r τ x p : Int} (hx : 1≤x) (hp : 1≤p) (hb : x ≤ 2*(τ*(3*r-1)))
    (hn : num x p ≤ 2*r) : Good r τ ⟨x,p,num x p⟩ := by
  have k := ceil_spec hx hp
  exact ⟨hx,hb,hp,k.1,hn,k.2.1,k.2.2.1⟩

theorem exactEdge {r τ X L R} (f : Good r τ X) (g : Good r τ L) (h : Good r τ R)
    (b : X.k+L.k≤2*r) (c : X.k+R.k≤2*r) (e : L.a+X.a+R.a=τ*(3*r-1)+X.u) :
    Check r τ L X R := by
  refine ⟨f,e,?_⟩
  rw [Good.zero g b,Good.zero h c]
  simpa using f.2.2.2.2.2.2


end E612.Large
