import TileDual
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}

def dist (X Y : Face) := need X Y+need Y X
def Odd (F : Face → Int) := ∀ X, F X.rev= -F X
def Lip (F : Face → Int) := ∀ X Y, F X-F Y≤dist X Y
def Charge (r t : Int) (F : Face → Int) :=
  ∀ T, Local r (t*(3*r-1)) T →
    2*t*r≤T.a+F T.head+T.f+F T.last.rev

theorem revNeed (X Y : Face) : need X.rev Y.rev=need X Y := by
  simp only [need,Face.rev];omega

theorem imbalance (X Y : Face) : need X Y-need Y X=X.mass-Y.mass := by
  have s (a b : Int) : max 0 (a-b)-max 0 (b-a)=a-b := by omega
  have := s X.a Y.a;have := s X.b Y.b;have := s X.c Y.c;have := s X.e Y.e
  unfold need Face.mass;omega

theorem antisym {P : Face → Int} (h : Inc P) (p : Paid r t P) :
    ∃ F : Face → Int, Odd F ∧ Lip F ∧ Charge r t F := by
  refine ⟨fun X=>P X-P X.rev,?_,?_,?_⟩
  · intro X; have e : X.rev.rev=X := rfl;dsimp only;rw [e];omega
  · intro X Y
    have a := h X Y; have b := h Y.rev X.rev
    rw [revNeed] at b;dsimp only;unfold dist;omega
  intro T v
  have c := p T v;have b := p _ (mirror v)
  change P T.head.rev-P T.last.rev≤T.a-t*r at b
  change 2*t*r≤T.a+(P T.head-P T.head.rev)+T.f+(P T.last.rev-P T.last)
  rw [Int.mul_assoc];omega

def rounded (F : Face → Int) (X : Face) := (F X+X.mass)/2

theorem integral {F : Face → Int} (o : Odd F) (e : Lip F) (s : Charge r t F) :
    Inc (rounded F) ∧ Paid r t (rounded F) := by
  constructor
  · intro X Y
    have a := e X Y;have b := imbalance X Y
    unfold dist at a;unfold rounded;omega
  intro T v
  have c := s T v
  rw [o,Int.mul_assoc] at c
  have h : T.last.mass-T.head.mass=T.f-T.a := by simp only [Tile.head,Tile.last,Face.mass];omega
  unfold rounded;omega

theorem reflected (hr : 2≤r) (ht : 1≤t) :
    ¬ Large.Counter r t ↔ ∃ F : Face → Int, Odd F ∧ Lip F ∧ Charge r t F := by
  rw [dual hr ht]
  constructor
  · rintro ⟨P,h,z⟩;exact antisym h z
  rintro ⟨F,o,l,s⟩;exact ⟨_,integral o l s⟩

theorem blade {F : Face → Int} (o : Odd F) (e : Lip F) (X : Face) :
    2*F X≤dist X X.rev ∧ -dist X X.rev≤2*F X := by
  have a := e X X.rev;have b := e X.rev X
  rw [o] at a b;unfold dist at *;omega

theorem oneUnit {F : Face → Int} (e : Lip F)
    (a b c d k : Int) (p : a≤k) :
    a+F ⟨a,b,c,d⟩ ≤ k+F ⟨k,b,c,d⟩ ∧
      k+F ⟨k,b,c,d⟩-(a+F ⟨a,b,c,d⟩)≤2*(k-a) := by
  have x := e ⟨a,b,c,d⟩ ⟨k,b,c,d⟩;have y := e ⟨k,b,c,d⟩ ⟨a,b,c,d⟩
  simp only [dist,need] at x y;omega

theorem sameFace {F : Face → Int} (o : Odd F) (a b : Int) :
    F ⟨a,b,b,a⟩=0 := by
  have h:=o ⟨a,b,b,a⟩
  simp only [Face.rev] at h;omega
end E612.Fold
