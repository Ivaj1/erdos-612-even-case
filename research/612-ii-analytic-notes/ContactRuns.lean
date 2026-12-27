import Std

/-!
A two-inequality exact criterion for runs of windows with dominant
central excess. All counts are specified by their ceiling intervals.
No input tables or imports from the historical project.
-/
namespace E612.Contacts
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

abbrev nn {a b : Int} := @Int.mul_nonneg a b
def Count (a u i : Int) := 1≤i ∧ (i-1)*u<a ∧ a≤i*u
def test (r a x b u p w i : Int) :=
  i≤2*r ∧ x+max 0 (a-(2*r-i)*u)+max 0 (b-(2*r-i)*w)≤i*p

def sides (p q w x z C i j : Int) :=
  (q-p)*i≤z+C ∧ (q-w)*j≤x+C

theorem necessary (r L x y z R P p q w W C i j : Int)
    (K : 2*r*q-y=x+z+C) (a : test r L x y P p q i)
    (b : test r y z R q w W j) : sides p q w x z C i j := by
  unfold test at *
  have u : x+(y-(2*r-i)*q)≤i*p := by omega
  have v : z+(y-(2*r-j)*q)≤j*w := by omega
  unfold sides
  grind

theorem floor_core (p q w x z C i j : Int) (hp : 0<p) (hw : 0<w) (dom : p+w<q)
    (hx : x≤i*p) (hz : z≤j*w) (s : sides p q w x z C i j) :
    (q-p-w)*i≤C := by
  obtain ⟨a,b⟩ := s
  have := nn (show 0≤q-w by omega) (show 0≤z+C-(q-p)*i by omega)
  have := nn (show 0≤q-w by omega) (show 0≤j*w-z by omega)
  have := nn (show 0≤w by omega) (show 0≤x+C-(q-w)*j by omega)
  have := nn (show 0≤w by omega) (show 0≤i*p-x by omega)
  by_cases bad : C<(q-p-w)*i
  · have := Int.mul_pos (show 0<q by omega) (show 0<(q-p-w)*i-C by omega)
    grind
  omega

theorem floor_caps (p q w x z C i j : Int) (hp : 0<p) (hw : 0<w) (dom : p+w<q)
    (hx : x≤i*p) (hz : z≤j*w) (s : sides p q w x z C i j) :
    (q-p-w)*i≤C ∧ (q-p-w)*j≤C := by
  have := floor_core w q p z x C j i hw hp (by omega) hz hx ⟨s.2,s.1⟩
  exact ⟨floor_core p q w x z C i j hp hw dom hx hz s, by grind⟩

theorem round_caps (p q w x z C i j h : Int) (hp : 0<p) (hw : 0<w) (dom : p+w<q)
    (hx : x≤i*p) (hz : z≤j*w) (s : sides p q w x z C i j)
    (hi : C<(q-p-w)*(h+1)) : x≤h*p ∧ z≤h*w := by
  obtain ⟨u,v⟩ := floor_caps p q w x z C i j hp hw dom hx hz s
  have t : i≤h := by
    by_cases k : h+1≤i
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤q-p-w by omega)
      omega
    omega
  have l : j≤h := by
    by_cases k : h+1≤j
    · have := Int.mul_le_mul_of_nonneg_left k (show 0≤q-p-w by omega)
      omega
    omega
  have := Int.mul_le_mul_of_nonneg_right t (show 0≤p by omega)
  have := Int.mul_le_mul_of_nonneg_right l (show 0≤w by omega)
  omega

theorem middle (r p q w x y z C i j k : Int) (hp : 0<p) (hw : 0<w)
    (dom : p+w<q) (K : 2*r*q-y=x+z+C) (hx : x≤i*p) (hz : z≤j*w)
    (hy : y≤k*q) (h : k≤2*r) (s : sides p q w x z C i j) :
    test r x y z p q w k := by
  let n := 2*r-k
  have c : (q-p-w)*n≤C := by
    by_cases bad : C<(q-p-w)*n
    · have u := round_caps p q w x z C i j (n-1) hp hw dom hx hz s (by grind)
      unfold n at *
      grind
    omega
  have a : y+(x-n*p)≤k*q := by
    by_cases e : i≤n
    · have := Int.mul_le_mul_of_nonneg_right e (show 0≤p by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_left (show n≤i by omega) (show 0≤q-p by omega)
    have := s.1
    unfold n at *
    grind
  have b : y+(z-n*w)≤k*q := by
    by_cases e : j≤n
    · have := Int.mul_le_mul_of_nonneg_right e (show 0≤w by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_left (show n≤j by omega) (show 0≤q-w by omega)
    have := s.2
    unfold n at *
    grind
  have ab : y+(x-n*p)+(z-n*w)≤k*q := by unfold n at *; grind
  unfold test
  unfold n at *
  omega

theorem noConflict (r p q w x z C i j : Int) (hp : 0<p) (hw : 0<w)
    (dom : p+w<q) (hx : x≤i*p) (hz : z≤j*w) (s : sides p q w x z C i j)
    (u : C<(q-p-w)*r) : i<r ∧ j<r := by
  obtain ⟨a,b⟩ := floor_caps p q w x z C i j hp hw dom hx hz s
  by_cases e : r≤i
  · have := Int.mul_le_mul_of_nonneg_left e (show 0≤q-p-w by omega)
    omega
  by_cases f : r≤j
  · have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    omega
  omega

theorem end_room (r a u i : Int) (hp : 0<u) (ha : a≤i*u) (hi : i<r) :
    a≤r*u := by
  have := Int.mul_le_mul_of_nonneg_right (show i≤r by omega) (show 0≤u by omega)
  omega

/-- The exterior hypotheses are automatic at a seam of two such triples. -/
theorem criterion (r L x y z R P p q w W C i k j : Int)
    (hp : 0<p) (hw : 0<w) (dom : p+w<q) (K : 2*r*q-y=x+z+C)
    (cx : Count x p i) (cy : Count y q k) (cz : Count z w j)
    (u : C<(q-p-w)*r) (hP : 0<P) (hW : 0<W) (l : L≤r*P) (v : R≤r*W) :
    (test r L x y P p q i ∧ test r x y z p q w k ∧ test r y z R q w W j) ↔
    sides p q w x z C i j := by
  constructor
  · rintro ⟨a,_,b⟩
    exact necessary r L x y z R P p q w W C i j K a b
  intro s
  obtain ⟨ix,sx,hx⟩ := cx
  obtain ⟨_,lo,hy⟩ := cy
  obtain ⟨jz,sz,hz⟩ := cz
  obtain ⟨ni,nj⟩ := noConflict r p q w x z C i j hp hw dom hx hz s u
  have hk : k≤2*r := by
    by_cases big : 2*r≤k-1
    · have := Int.mul_le_mul_of_nonneg_right big (show 0≤q by omega)
      have := Int.mul_pos (show 0<q-p-w by omega) (show 0<i by omega)
      have := (floor_caps p q w x z C i j hp hw dom hx hz s).1
      have := nn (show 0≤i-1 by omega) (show 0≤p by omega)
      have := nn (show 0≤j-1 by omega) (show 0≤w by omega)
      -- positivity of x and z follows from their count intervals
      grind
    omega
  refine ⟨?_,middle r p q w x y z C i j k hp hw dom K hx hz hy hk s,?_⟩
  · have := Int.mul_le_mul_of_nonneg_right (show r≤2*r-i by omega) (show 0≤P by omega)
    have := s.1
    have a : x+(y-(2*r-i)*q)≤i*p := by grind
    unfold test
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show r≤2*r-j by omega) (show 0≤W by omega)
    have := s.2
    have b : z+(y-(2*r-j)*q)≤j*w := by grind
    unfold test
    omega

theorem eligible (r t p q w : Int) (hr : 1≤r) (hm : p+q+w≤3*t) (hq : t<q) :
    (2*q-3*t)*r+t-q<(q-p-w)*r := by
  have := nn (show 0≤3*t-p-q-w by omega) (show 0≤r by omega)
  grind

-- The losses in rounded width are not independent at consecutive triples.
theorem seam (p q w h P Q W H x z X Z : Int)
    (hx : x≤p*h) (hz : z≤w*h) (hX : X≤P*H) (hZ : Z≤W*H)
    (a : X+q=x+w) (b : z+Q=Z+P) :
    max (P*H-p*h+q-w) (-(P*H-p*h+q-w)) +
      max (w*h-W*H+Q-P) (-(w*h-W*H+Q-P)) ≤
      (p*h-x)+(w*h-z)+(P*H-X)+(W*H-Z) := by
  omega

theorem same (p q w h P W x z X Z : Int)
    (hx : x≤p*h) (hz : z≤w*h) (hX : X≤P*h) (hZ : Z≤W*h)
    (a : X+q=x+w) (b : z+q=Z+P) (e : p+w=P+W) :
    let v := 2*q-(p+w)+(2*h-1)*(P-p)
    max v (-v) ≤ (p+w)*h-(x+z)+((P+W)*h-(X+Z)) := by
  dsimp
  have := congrArg (fun u => u*h) e
  have l : 2*q-(p+w)+(2*h-1)*(P-p)≤(p+w)*h-(x+z)+((P+W)*h-(X+Z)) := by grind
  have u : -(2*q-(p+w)+(2*h-1)*(P-p))≤(p+w)*h-(x+z)+((P+W)*h-(X+Z)) := by grind
  omega

end E612.Contacts

