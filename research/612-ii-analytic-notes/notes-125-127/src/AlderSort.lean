import AlderPlanks
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


variable {x0 x1 : Strip} {xs : List Strip}
theorem sawCons : Saw r j C (x0::xs) ↔
    (Inside r j x0.span ∧ C≤x0.height) ∨ Saw r j C xs := by
  unfold Saw
  constructor
  · rintro (v|⟨t,f,c,d⟩)
    · exact .inr (.inl v)
    rcases List.mem_cons.mp f with rfl|m
    · exact .inl ⟨c,d⟩
    exact .inr (.inr ⟨_,m,c,d⟩)
  rintro (⟨i,t⟩|v|⟨t,f,c,d⟩)
  · exact .inr ⟨_,List.mem_cons_self,i,t⟩
  · exact .inl v
  exact .inr ⟨_,List.mem_cons_of_mem _ f,c,d⟩

theorem sawIns (hr : 0≤r) (v : Saw r j C (x0::xs)) :
    Saw r j C (addStrip x0 xs) := by
  induction xs with
  | nil => exact v
  | cons y ys ih =>
    rw [addStrip];split
    · exact v
    split
    · rename_i f g
      rcases sawCons.mp v with ⟨u,w⟩|d
      · obtain ⟨l,t⟩:=g
        have :=Int.mul_le_mul_of_nonneg_right l hr
        have :=Int.mul_le_mul_of_nonneg_right t hr
        apply sawCons.mpr;left;unfold Inside at *;omega
      exact d
    rw [sawCons,sawCons] at v
    rw [sawCons]
    rcases v with a|b|d
    · exact .inr (ih (sawCons.mpr (.inl a)))
    · exact .inl b
    exact .inr (ih (sawCons.mpr (.inr d)))

theorem sawOrder (hr : 0≤r) (e : Saw r j C xs) : Saw r j C (xs.foldr addStrip []) := by
  induction xs with
  | nil => exact e
  | cons x xs ih =>
    rw [List.foldr_cons];apply sawIns hr;rw [sawCons] at *
    exact e.imp_right ih

theorem ceilingOK (xs : List Strip) (v : Saw r j C xs) : C≤high xs := by
  induction xs with
  | nil => simpa [Saw,high] using v
  | cons t ts ih =>
    rw [high];rcases sawCons.mp v with ⟨_,u⟩|e
    · omega
    have :=ih e;omega

theorem exactInterval (hr : 250≤r) (z : b*r≤h) (u : 0≤j) (v : j<56000*r) :
    Saw r j (rate r h j) (order b) :=
  sawOrder (by omega) (rows hr z u v)

end E612.Alder
