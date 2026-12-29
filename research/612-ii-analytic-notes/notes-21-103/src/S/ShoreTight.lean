import ShoreMeet
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

def splice (u : Series) (k : Nat) (x : Int) : Series :=
  fun j => if j=k then x else u j

theorem patch (s : Trail r n a b t) (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (m : B≤A)
    (p : pivot r (t k) (a k) (b k) A B)
    (q : pivot r (t (k+1)) A B (a (k+2)) (b (k+2))) :
    WithFixed r n t a b (splice a (k+1) A) (splice b (k+1) B) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j e
    by_cases g : j=k+1
    · subst j;simp only [splice,ite_true];exact ⟨p.hz,m,p.finish⟩
    simp only [splice,ite_eq_right g];exact s.on j e
  · intro j e
    by_cases g : j=k
    · subst j;simp only [splice,ite_eq_right (by omega : k≠k+1),ite_true];exact p
    by_cases c : j=k+1
    · subst j;simp only [splice,ite_eq_right (by omega : k+1+1≠k+1),ite_true];exact q
    simp only [splice,ite_eq_right c,ite_eq_right (by omega : j+1≠k+1)]
    exact s.go j e
  · simp only [splice,ite_eq_right (by omega : 0≠k+1),ite_eq_right (by omega : n≠k+1),and_self]
  intro j e v
  have c : j≠k+1 := by intro eq;subst j;omega
  have f : j+1≠k+1 := by intro eq;have : j=k:=(by omega);rw [this] at v;omega
  simp only [splice,ite_eq_right c,ite_eq_right f,and_self]

theorem cannot (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1)) (m : B≤A)
    (p : pivot r (t k) (a k) (b k) A B)
    (q : pivot r (t (k+1)) A B (a (k+2)) (b (k+2))) :
    a (k+1)≤A ∧ b (k+1)≤B := by
  have z:=d _ _ (patch s i l h m p q) (k+1) (by omega)
  simpa [splice] using z

theorem tightB (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (v : 1≤B) (j : fit r (t (k+1)) (a (k+1)) (b (k+2)) (B+t (k+1)-b (k+2))) :
    b (k+1)≤B := by
  by_cases lt : B≤b (k+1)
  · have g := (s.on (k+1) (by omega)).2.1
    exact (cannot s d i l h (by omega : B≤a (k+1))
      (dually (lowerFirst (dually (s.go k (by omega))) l v lt))
      (lowerSecond (s.go (k+1) i) h v lt j)).2
  omega

theorem tightA (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (v : b (k+1)≤A) (j : fit r (t k) (b (k+1)) (a k) (A+t k-a k)) :
    a (k+1)≤A := by
  have b0 := (s.on (k+1) (by omega)).1
  by_cases lt : A≤a (k+1)
  · have e : 1≤A := by omega
    exact (cannot s d i l h v (dually (lowerSecond (dually (s.go k (by omega))) l e lt j))
      (lowerFirst (s.go (k+1) i) h e lt)).1
  omega

theorem mono (s : Trail r n a b t) (d : least r n t a b)
    (i : k+1<n) (l : 14≤t k) (h : 14≤t (k+1))
    (u : b (k+1)<a (k+1)) :
    a (k+1)<a k ∧ b (k+1)≤b (k+2) := by
  have f:=s.go k (by omega)
  have g:=s.go (k+1) i
  have ha:= f.hx;have hb:=f.hz;have hl:=f.hL;have hp:=f.hp
  have m:= (s.on k (by omega)).2.1
  have j: fit r (t k) (b (k+1)) (a k) (t k-1) := drop f.hr l hb ha (by omega)
  have v : b (k+1)≤a k-1 := by
    by_cases e : b (k+1)≤a k-1
    · exact e
    have b1 : b (k+1)≤a (k+1) := by omega
    have z := tightA s d i l h (Int.le_refl (b (k+1)))
      (better (enough f.hr l) hb hb (by omega) ha ha (by omega) (by omega) j)
    omega
  have x := tightA s d i l h v (by rw [show a k-1+t k-a k=t k-1 by omega];exact j)
  have y : b (k+1)≤b (k+2) := tightB s d i l h g.hz
    (by rw [show b (k+2)+t (k+1)-b (k+2)=t (k+1) by omega];exact base f.hr h g.hz)
  omega
end E612.Shore
