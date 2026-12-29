import Std

namespace E612.Large

structure Pt where
  a : Int
  u : Int
  k : Int

def Good (r τ : Int) (X : Pt) : Prop :=
  1 ≤ X.a ∧ X.a ≤ 2*(τ*(3*r-1)) ∧ 1 ≤ X.u ∧ 1 ≤ X.k ∧ X.k ≤ 2*r ∧
  (X.k-1)*X.u < X.a ∧ X.a ≤ X.k*X.u

def tax (r : Int) (X L : Pt) : Int := max 0 (L.a - (2*r-X.k)*L.u)

def Check (r τ : Int) (L X R : Pt) : Prop :=
  Good r τ X ∧ L.a+X.a+R.a=τ*(3*r-1)+X.u ∧ X.a+tax r X L+tax r X R ≤ X.k*X.u

theorem Check.rev {r τ L X R} (h : Check r τ L X R) : Check r τ R X L := by
  unfold Check at *
  exact ⟨h.1, by omega, by omega⟩

def Scan (r τ : Int) (L X : Pt) : List Pt → Pt → Pt → Prop
  | [], Z, R => L=Z ∧ X=R
  | Y::ys, Z, R => X=Y ∧ ∃ A, Check r τ L X A ∧ Scan r τ X A ys Z R

theorem Scan.cat {r τ L X B A Z R xs ys}
    (f : Scan r τ L X xs B A) (g : Scan r τ B A ys Z R) :
    Scan r τ L X (xs++ys) Z R := by
  induction xs generalizing L X with
  | nil =>
    simp [Scan] at f
    obtain ⟨rfl, rfl⟩ := f
    exact g
  | cons x xs ih =>
    rw [Scan] at f
    obtain ⟨hx,a,hc,hs⟩ := f
    rw [List.cons_append,Scan]
    exact ⟨hx,a,hc,ih hs⟩

def net (τ : Int) (ys : List Pt) := (ys.map (fun x => x.u-τ)).sum

theorem Scan.sum {r τ L X Z R ys} (h : Scan r τ L X ys Z R) :
    3*((ys.map Pt.a).sum - τ*r*(ys.length : Int)) =
      net τ ys + (X.a-L.a)+(Z.a-R.a) := by
  induction ys generalizing L X with
  | nil =>
    simp [Scan] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [net]
    omega
  | cons y ys ih =>
    rw [Scan] at h
    obtain ⟨rfl,A,hc,hs⟩ := h
    have e := ih hs
    unfold Check at hc
    simp only [net,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.mul_add,Int.mul_one] at e ⊢
    grind

inductive Segment (r τ : Int) : Pt → Pt → Pt → Pt → Int → Prop where
| one {L X R} : Check r τ L X R → Segment r τ L X X R (X.u-τ)
| join {L X B A Z R s t} : Segment r τ L X B A s → Segment r τ B A Z R t →
    Segment r τ L X Z R (s+t)

theorem Segment.rev {r τ L X B A s} (h : Segment r τ L X B A s) :
    Segment r τ A B X L s := by
  induction h with
  | one h => exact one h.rev
  | join _ _ f g => rw [Int.add_comm]; exact g.join f

theorem Segment.realize {r τ L X B A s} (h : Segment r τ L X B A s) :
    ∃ ys, ys ≠ [] ∧ Scan r τ L X ys B A ∧ net τ ys=s := by
  induction h with
  | @one L X R hc => exact ⟨[X],by simp,⟨rfl,R,hc,rfl,rfl⟩,by simp [net]⟩
  | join _ _ f g =>
    obtain ⟨xs,hx,fx,ex⟩ := f
    obtain ⟨ys,_,gy,ey⟩ := g
    exact ⟨xs++ys, by simp [hx],fx.cat gy, by simp [net] at ex ey ⊢; omega⟩

def Failure (r τ : Int) :=
  ∃ (L X : Pt) (ys : List Pt), ys ≠ [] ∧ Scan r τ L X ys L X ∧
   (ys.map Pt.a).sum < τ*r*(ys.length : Int)

theorem Segment.closed {r τ L X s} (h : Segment r τ L X L X s) (hs : s<0) : Failure r τ := by
  obtain ⟨ys,hy,f,e⟩ := h.realize
  have g := f.sum
  exact ⟨L,X,ys,hy,f,by omega⟩

end E612.Large
