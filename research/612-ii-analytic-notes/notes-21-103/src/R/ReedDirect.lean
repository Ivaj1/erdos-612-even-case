import ReedPair
namespace E612.Reed
open E612.Large E612.Pairing E612.Delta
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {t P Q H J A B p q u v z w x y f g k h i j a b c e m n : Int}

variable {r : Int} {L X R Z : Pt}
def step (r t : Int) (L X R : Pt) : Bool := by
  let v : Decidable (Check r t L X R) := by unfold Check Good;infer_instance
  exact @decide _ v

theorem single (h : step r t L X R=true) : Check r t L X R := by
  letI : Decidable (Check r t L X R) := by unfold Check Good;infer_instance
  unfold step at h
  exact of_decide_eq_true h

def through (r t : Int) (Z R : Pt) : Pt → List Pt → Bool
| _, [] => false
| l, [x] => step r t l x R && decide (x.a=Z.a ∧ x.u=Z.u ∧ x.k=Z.k)
| l, x::y::xs => step r t l x y && through r t Z R x (y::xs)

theorem legal {xs : List Pt} (h : through r t Z R L (X::xs)=true) :
    Scan r t L X (X::xs) Z R := by
  induction xs generalizing L X with
  | nil =>
    simp only [through,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨i,a,b,c⟩:=h
    have e : X=Z := by cases X;cases Z;congr <;> assumption
    exact ⟨rfl,R,single i,e,rfl⟩
  | cons y ys ih =>
    rw [through,Bool.and_eq_true] at h
    exact ⟨rfl,y,single h.1,ih h.2⟩

def decorate (d : Int) : Int → Int → List Int → List Pt
| _, _, [] => []
| l, x, [a] => [cell a (l+a+x-d)]
| l, x, a::b::s => cell a (l+a+b-d)::decorate d a x (b::s)

def points (r t : Int) (s : List Int) := decorate (t*(3*r-1)) (s.getLastD 0) (s.headD 0) s
def closed (r t : Int) : List Pt → Bool
| [] => false
| x::xs =>
  let z:=(x::xs).getLastD x
  through r t z x z (x::xs) && decide (((x::xs).map Pt.a).sum<t*r*((x::xs).length:Int))

theorem direct {s : List Int} (h : closed r t (points r t s)=true) : Counter r t := by
  generalize points r t s=ps at h
  cases ps with
  | nil => contradiction
  | cons x xs =>
    simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Failure.counter ⟨_,_,_,by simp,legal h.1,h.2⟩
end E612.Reed
