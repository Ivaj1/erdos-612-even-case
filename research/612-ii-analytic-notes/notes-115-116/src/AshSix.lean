import AshRim
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem crossed (hx : 1≤x) (hr : 2≤r) (hp : 1≤p) (hq : 1≤q)
    (h : x*q+y*p≤2*r*p*q) (e : x≤y) (u : q≤p)
    (a : p*d≤p*(y+(2*r-1)*p)+(2*r*p-x)*(x-y))
    (b : q*d≤q*(x+(2*r-1)*q)+(2*r*q-y)*(y-x)) :
    2*d≤(3*r-1)*(p+q) := by
  have v : x+y≤r*(p+q) := by
    have :=Int.mul_nonneg (show 0≤r by omega) (sq (p-q))
    have :=Int.mul_nonneg (show 0≤p-q by omega) (show 0≤y-x by omega)
    by_cases g : r*(p+q)<x+y
    · have :=Int.mul_lt_mul_of_pos_right g (show 0<p+q by omega)
      grind
    omega
  have w : x*q≤y*p := Int.le_trans (Int.mul_le_mul_of_nonneg_right e (show 0≤q by omega))
    (Int.mul_le_mul_of_nonneg_left u (show 0≤y by omega))
  have k:=Int.mul_nonneg (show 0≤y-x by omega) (show 0≤y*p-x*q by omega)
  have z:=Int.mul_le_mul_of_nonneg_right a (show 0≤q by omega)
  have l:=Int.mul_le_mul_of_nonneg_right b (show 0≤p by omega)
  have i:=Int.mul_pos (show 0<p by omega) (show 0<q by omega)
  by_cases g : (x+y)+(2*r-1)*(p+q)<2*d
  · have :=Int.mul_lt_mul_of_pos_right g i
    grind
  grind

theorem order (hr : 2≤r) (a : Check r t A X Y) (b : Check r t X Y B)
    (u : Y.u≤X.u) (f : fits r t A X) (g : fits r t B Y) :
    2*t≤X.u+Y.u := by
  have k : 2*(t*(3*r-1))≤(3*r-1)*(X.u+Y.u) := by
    rcases Int.le_total Y.a X.a with e|e
    · exact same a.1.1 hr a.1.2.2.1 b.1.2.2.1 (pair a b) e u (rim b.rev g)
    exact crossed a.1.1 hr a.1.2.2.1 b.1.2.2.1 (pair a b) e u (rim a f) (rim b.rev g)
  by_cases e : X.u+Y.u<2*t
  · have :=Int.mul_lt_mul_of_pos_left e (show 0<3*r-1 by omega);grind
  omega

theorem both (hr : 2≤r) (a : Check r t A X Y) (b : Check r t X Y B)
    (f : fits r t A X) (g : fits r t B Y) : 0≤X.u+Y.u-2*t := by
  rcases Int.le_total Y.u X.u with e|e
  · have :=order hr a b e f g;omega
  have :=order hr b.rev a.rev e g f;omega

theorem nontrivial {s : List Int} (hr : 2≤r) (g : Bad r t s) : 2≤s.length := by
  obtain ⟨A,X,Y,B,v,f,p,c⟩:=g
  cases v with
  | one a b =>
    have :=both hr a b f p;simp at c;omega
  | more h j _ e =>
    have :=List.length_pos_iff.mpr (neq e)
    simp;omega
end E612.Ash
