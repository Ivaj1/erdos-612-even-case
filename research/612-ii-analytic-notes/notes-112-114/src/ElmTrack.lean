import LargePort
import LargeCounter
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
inductive Track (r τ : Int) : Pt → Pt → Pt → Pt → Int → Int → Prop where
| one {L X R} : Check r τ L X R → Track r τ L X X R (X.u-τ) 1
| join {L X B A Z R s t m n} : Track r τ L X B A s m → Track r τ B A Z R t n →
    Track r τ L X Z R (s+t) (m+n)

theorem Track.rev {r τ L X B A s m} (h : Track r τ L X B A s m) :
    Track r τ A B X L s m := by
  induction h with
  | one h => exact one h.rev
  | @join L X B A Z R s t m n _ _ f g => rw [Int.add_comm s t,Int.add_comm m n]; exact g.join f

theorem Track.realize {r τ L X B A s m} (h : Track r τ L X B A s m) :
    ∃ ys, ys ≠ [] ∧ Scan r τ L X ys B A ∧ net τ ys=s ∧ (ys.length:Int)=m := by
  induction h with
  | @one L X R hc => exact ⟨[X],by simp,⟨rfl,R,hc,rfl,rfl⟩,by simp [net]⟩
  | join _ _ f g =>
    obtain ⟨xs,hx,fx,ex,en⟩ := f
    obtain ⟨ys,_,gy,ey,em⟩ := g
    exact ⟨xs++ys, by simp [hx],fx.cat gy, by constructor <;> simp [net] at ex ey ⊢ <;> omega⟩


def UnitWord (r t : Int) := ∃ (L X : Pt) (ys : List Pt),
  (ys.length : Int)=6*r-5 ∧ ys ≠ [] ∧ Scan r t L X ys L X ∧
  (ys.map Pt.a).sum+1 = t*r*(ys.length : Int)

variable {r t : Int} {L X : Pt}
theorem measure {n : Int} (s : Track r t L X L X n (6*r-5)) (f : n = -3) :
    UnitWord r t := by
  obtain ⟨ys,hy,o,e,g⟩:=s.realize
  have v:=o.sum
  exact ⟨L,X,ys,g,hy,o,by omega⟩

theorem counter (h : UnitWord r t) : Counter r t := by
  obtain ⟨L,X,ys,_,hy,f,e⟩:=h
  exact Failure.counter ⟨L,X,ys,hy,f,by omega⟩
end E612.Elm
