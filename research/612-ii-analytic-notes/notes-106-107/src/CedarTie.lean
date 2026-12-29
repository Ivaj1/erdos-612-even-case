import CedarPort
namespace E612.Cedar
open Large HalfCore Quoin
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n : Int}
variable {A B C X Y Z U V : Pt}

def Slim (r t : Int) := t*(3*r-1)<4*r*r

theorem excess (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (f : X.k+Y.k=2*r+1) (b : left Y≤i ∧ left X≤j)
    (a : X.k≤left X) (c : Y.k≤left Y) : 4*r*r≤t*(3*r-1) := by
  have l:=left_add X;have w:=left_add Y
  have p:=h.cap;have q:=g.cap
  have h₁:=h.good.2.2.2.1;have h₂:=g.good.2.2.2.1
  let M:=min X.u Y.u
  have n : 2*r+1≤M:=by unfold M;omega
  have e : 1+X.a+Y.a≤t*(3*r-1)+M := by
    have :=h.outer;have :=g.outer;unfold M;omega
  have x₁ : (X.k-1)*M+X.k≤X.a := by
    have :=Int.mul_le_mul_of_nonneg_left (show M≤X.u by unfold M;omega) (show 0≤X.k-1 by omega)
    unfold left at a;omega
  have y₁ : (Y.k-1)*M+Y.k≤Y.a := by
    have :=Int.mul_le_mul_of_nonneg_left (show M≤Y.u by unfold M;omega) (show 0≤Y.k-1 by omega)
    unfold left at c;omega
  have zz : (X.k-1)*M+X.k+((Y.k-1)*M+Y.k)=(2*r-2)*M+2*r+1+M := by grind
  have :=Int.mul_le_mul_of_nonneg_left n (show 0≤2*r-2 by omega)
  grind

theorem corner (s : Slim r t) (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (f : X.k+Y.k=2*r+1) (b : left Y≤i ∧ left X≤j) :
    left X=base X.a X.k ∨ left Y=base Y.a Y.k := by
  obtain ⟨a,p,q,c⟩:=debris h.good
  obtain ⟨a',p',q',c'⟩:=debris g.good
  by_cases u : left X=base X.a X.k ∨ left Y=base Y.a Y.k
  · exact u
  have :=excess h g f b (c (by omega)) (c' (by omega))
  unfold Slim at s;omega

def shift (d α β x i : Int) : Int :=
  if i<β then 2*d+1 else if x=α then -min (2*d) (i-β) else x-α

theorem tie {α β : Int} (h : 1≤α) (p : α≤x) (u : x≤2*d)
    (g : 1≤β) (q : β≤y) (v : y≤2*d)
    (b : y≤i ∧ x≤j → x=α ∨ y=β) :
    shift d α β x i+shift d β α y j≤0 ↔ y≤i ∧ x≤j := by
  unfold shift
  repeat' first | split | omega

def value (r t : Int) (X : Pt) (y i : Int) :=
  shift (t*(3*r-1)) (base X.a X.k) (base y (2*r+1-X.k)) (left X) i

theorem ties (s : Slim r t) (h : Face r t X Y.a i) (g : Face r t Y X.a j)
    (f : X.k+Y.k=2*r+1) :
    value r t X Y.a i+value r t Y X.a j≤0 ↔ accepts r X Y i j := by
  unfold value
  rw [show 2*r+1-X.k=Y.k by omega,show 2*r+1-Y.k=X.k by omega,onEdge h g f]
  have :=h.good.2.1;have :=g.good.2.1
  obtain ⟨a,p,q,_⟩:=debris h.good
  obtain ⟨a',p',q',_⟩:=debris g.good
  exact tie a p (by omega) a' p' (by omega) (corner s h g f)

end E612.Cedar
