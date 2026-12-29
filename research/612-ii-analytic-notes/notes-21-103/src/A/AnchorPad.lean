import AnchorCut
namespace E612.Anchor
open Large Boxes Seat
set_option maxHeartbeats 4300000
set_option linter.unusedVariables false
variable {r t d n₀ e m u z x y p h j : Int} {f g : Boxes.Vec} {k n i : Nat} {X Y Z A B : Pt}


def door (d h x : Int) : Pt := ⟨x,x+d+h,1⟩
def next (d x : Int) : Pt := ⟨2*d,x+3*d,1⟩
def cost3 (d h t x : Int) := 2*x+9*d+h-3*t

theorem plain (s : Setup r t p h j) (a : 1≤x) (b : x≤2*d) (e : d=t*(3*r-1)) :
    endOK r t h (door d h x) := by
  have := s.hh; have := s.bound; have := s.hr
  unfold endOK Large.Good;simp only [door,Int.one_mul];omega

theorem zero (hr : 2≤r) (ok : X.a≤X.u) (a : Y.k=1) (b : 0<X.u) :
    tax r Y X=0 := by
  have := Int.mul_le_mul_of_nonneg_right (show 1≤2*r-Y.k by omega) (show 0≤X.u by omega)
  rw [Int.one_mul] at this
  unfold tax;omega

theorem padding (s : Setup r t p h j) (a : 1≤x) (b : x≤2*d) (e : d=t*(3*r-1)) :
    Segment r t (seat h) (door d h x) (block d) (block d) (cost3 d h t x) := by
  have hr := s.hr; have hh := s.hh; have hb := s.bound
  have i : Check r t (seat h) (door d h x) (next d x) := by
    refine ⟨(plain s a b e).1,?_,?_⟩
    · simp only [seat,door,next];omega
    rw [zero hr (X:=next d x) (by simp [next];omega) rfl (by simp [next];omega)]
    simp only [seat,door,tax,Int.one_mul,Int.mul_one];omega
  have l : Check r t (door d h x) (next d x) (block d) := by
    unfold Check Large.Good
    rw [zero hr (X:=door d h x) (by simp [door];omega) rfl (by simp [door];omega),
        zero hr (X:=block d) (by simp [block];omega) rfl (by simp [block];omega)]
    simp only [door,next,block,Int.one_mul];omega
  have m : Check r t (next d x) (block d) (block d) := by
    unfold Check Large.Good
    rw [zero hr (X:=next d x) (by simp [next];omega) rfl (by simp [next];omega),
        zero hr (X:=block d) (by simp [block];omega) rfl (by simp [block];omega)]
    simp only [next,block,Int.one_mul];omega
  rw [show cost3 d h t x=(door d h x).u-t+((next d x).u-t+((block d).u-t))
    by unfold cost3;simp only [door,next,block];omega]
  exact (Segment.one i).join ((Segment.one l).join (Segment.one m))

def openArc (r t h x g : Int) : Prop :=
  let d := t*(3*r-1)
  Segment r t (seat h) (door d h x) (door d h x) (seat h) (3*g-x-x+2*h)

theorem anyLoss (s : Setup r t p h j) (a : 1≤x) (b : x≤2*(t*(3*r-1))) (c : Counter r t)
    (M : Int) : ∃ g, openArc r t h x g ∧ g<M := by
  let d:=t*(3*r-1)
  obtain ⟨u,m,e,l,i⟩ := extract s c (3*M-6*x-18*d+6*t)
  have w := padding s a b rfl
  refine ⟨l+2*x+6*d-2*t,?_,by omega⟩
  unfold openArc
  have z := w.join (m.join w.rev)
  rw [show 3*(l+2*x+6*d-2*t)-x-x+2*h=cost3 d h t x+(u+cost3 d h t x) by unfold cost3;omega]
  exact z

end E612.Anchor
