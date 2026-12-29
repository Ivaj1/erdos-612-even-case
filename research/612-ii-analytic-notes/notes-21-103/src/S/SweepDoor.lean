import ContactRuns
import Seams
namespace E612.Corridor
open Contacts
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r t p q w L x y z R P W i j k n C d a b u v A B : Int}

def Door (q p C A B : Int) : Prop :=
  ∃ i : Int, 0≤i ∧ A≤(i+1)*p ∧ (q-p)*i≤B+C

theorem ease (e : Door q p C x L) (h : A≤x) (g : L≤B)
    (pa : p≤P)
    (f : w-P≤q-p) (l : C≤d) :
    Door w P d A B := by
  obtain ⟨i,h0,u,v⟩ := e
  have := Int.mul_le_mul_of_nonneg_left pa (show 0≤i+1 by omega)
  have := Int.mul_le_mul_of_nonneg_right f h0
  exact ⟨i,h0,by omega,by omega⟩

theorem move (e : Door q p C x L) (h : A≤x) (g : L≤B) : Door q p C A B :=
  ease e h g (by omega) (by omega) (by omega)

theorem door (c : Count x p i) (h : 0<p) (g : p≤q) :
    Door q p C x L ↔ (q-p)*i≤L+(q-p)+C := by
  unfold Count at c
  constructor
  · rintro ⟨j,z,m,v⟩
    have l : i-1≤j := by
      by_cases e : j+1≤i-1
      · have := Int.mul_le_mul_of_nonneg_right e (show 0≤p by omega);omega
      omega
    have := Int.mul_le_mul_of_nonneg_left l (show 0≤q-p by omega)
    grind
  intro u; exact ⟨i-1,by omega,by grind,by grind⟩

theorem both (cx : Count x p i) (cz : Count z w j)
    (hp : 0<p) (hw : 0<w) (a : p≤q) (b : w≤q)
    (g : L+q=z+p) (h : R+q=x+w) :
    (Door q p C x L ∧ Door q w C z R) ↔ sides p q w x z C i j := by
  rw [door cx hp a,door cz hw b]
  unfold sides;omega

theorem forced (cx : Count x p i) (cz : Count z w j)
    (hp : 0<p) (hw : 0<w) (a : p≤q) (b : w≤q)
    (g : L+q=z+p) (h : R+q=x+w) (K : 2*r*q-y=x+z+C)
    (tx : test r L x y P p q i) (tz : test r y z R q w W j) :
    Door q p C x L ∧ Door q w C z R :=
  (both cx cz hp hw a b g h).mpr (necessary r L x y z R P p q w W C i j K tx tz)

def offset (r t q : Int) := (2*q-3*t)*r+t-q

structure Cheap (t p q w : Int) : Prop where
  p0 : 0<p
  w0 : 0<w
  sum : p+q+w≤3*t
  big : 3*t<2*q

theorem exactTriple (e : Cheap t p q w) (hr : 1≤r)
    (cx : Count x p i) (cy : Count y q k) (cz : Count z w j)
    (g : L+q=z+p) (h : R+q=x+w) (K : x+y+z=t*(3*r-1)+q)
    (hP : 0<P) (hW : 0<W) (l : L≤r*P) (v : R≤r*W) :
    (test r L x y P p q i ∧ test r x y z p q w k ∧ test r y z R q w W j) ↔
      (Door q p (offset r t q) x L ∧ Door q w (offset r t q) z R) := by
  rcases e with ⟨hp,hw,s,b⟩
  rw [both cx cz hp hw (by omega) (by omega) g h]
  exact criterion r L x y z R P p q w W _ i k j hp hw (by omega)
    (by unfold offset;grind) cx cy cz (eligible r t p q w hr s (by omega)) hP hW l v

theorem free (e : Cheap t p q w) (hr : 1≤r)
    (cx : Count x p i) (cz : Count z w j) (g : L+q=z+p) (h : R+q=x+w)
    (f : Door q p (offset r t q) x L) (b : Door q w (offset r t q) z R) :
    i<r ∧ j<r ∧ x≤(r-1)*p ∧ z≤(r-1)*w ∧ x+z≤(r-1)*(3*t-q) := by
  rcases e with ⟨hp,hw,s,b0⟩
  have t0 := (both cx cz hp hw (by omega) (by omega) g h).mp ⟨f,b⟩
  obtain ⟨ii,jj⟩ := noConflict r p q w x z _ i j hp hw (by omega) cx.2.2 cz.2.2 t0
    (eligible r t p q w hr s (by omega))
  have h1 := Int.mul_le_mul_of_nonneg_right (show i≤r-1 by omega) (show 0≤p by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right (show j≤r-1 by omega) (show 0≤w by omega)
  have h3 := Int.mul_le_mul_of_nonneg_left (show p+w≤3*t-q by omega) (show 0≤r-1 by omega)
  rw [Int.mul_add] at h3
  exact ⟨ii,jj,by have := cx.2.2;omega,by have := cz.2.2;omega,by have := cx.2.2;have := cz.2.2;omega⟩

theorem nine (e : Cheap 9 p q w) (hr : 16≤r)
    (cx : Count x p i) (cz : Count z w j) (g : L+q=z+p) (h : R+q=x+w)
    (f : Door q p (offset r 9 q) x L) (b : Door q w (offset r 9 q) z R)
    (K : x+y+z=9*(3*r-1)+q) :
    Seams.lit r x L ∧ Seams.lit r R z ∧ 1≤y ∧ y≤2*(27*r-9) := by
  have a1 := free e (by omega) cx cz g h f b
  rcases e with ⟨hp,hw,s,b0⟩
  have := Int.mul_le_mul_of_nonneg_left (show 3*9-q≤13 by omega) (show 0≤r-1 by omega)
  have := Int.mul_nonneg (show 0≤i-1 by unfold Count at *;omega) (show 0≤p by omega)
  have := Int.mul_nonneg (show 0≤j-1 by unfold Count at *;omega) (show 0≤w by omega)
  unfold Seams.lit;unfold Count at cx cz;omega

end E612.Corridor
