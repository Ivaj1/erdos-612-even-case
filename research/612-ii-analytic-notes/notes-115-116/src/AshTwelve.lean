import AshPaths
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem lossEleven : pool 11 10 L11I R11I (-3) :=
  ⟨L11K,R11K,-10,-3,10,by simpa using lineL11,by simpa using lineR11,by simpa using total11,by decide⟩

theorem tieTwelve : pool 12 10 L12I R12I 0 :=
  ⟨L12K,R12K,-1,-9,10,by simpa using lineL12,by simpa using lineR12,by simpa using total12,by decide⟩

theorem restSixteen : pool 16 10 L16I R16I 2 :=
  ⟨L16K,R16K,-8,0,10,by simpa using lineL16,by simpa using lineR16,by simpa using total16,by decide⟩

theorem dueSixteen : need 16 10 L16I L16I 20 := by
  let X : Pt:=⟨49,5,10⟩
  have c : Check 16 10 L16I.1 X X := by unfold X;decide
  have h : Check 16 10 X L16I.1 L16I.2 := by unfold X;decide
  have w : off 16 10 (L16I.1,X) L16I :=
    ⟨voidFace h.1 (.inr (by unfold X;decide)),⟨_,rfl,rfl,h,Int.le_refl _,Int.le_refl _⟩,startL16⟩
  exact ⟨by decide,(L16I.1,X),(L16I.1,X),⟨⟨h.1,h.1,c,c.rev⟩,rfl⟩,w,w⟩

theorem propagated : Load 16 10 L16I 8 :=
  .more (b:=10) dueSixteen restSixteen .zero (by decide) (by decide)

theorem elevenFails : Counter 11 10 := by
  by_cases p : Counter 11 10
  · exact p
  have :=(clear ⟨by decide,by decide⟩ p).2 _ _ _ _ _ .zero .zero lossEleven
  omega

theorem sixteenFails : Counter 16 10 := by
  by_cases p : Counter 16 10
  · exact p
  have :=(clear ⟨by decide,by decide⟩ p).2 _ _ _ _ _ propagated .zero restSixteen
  omega

theorem pinned {F : Fund} (v : Budget 12 10 F) :
    F L12I=0 ∧ F R12I=0 ∧ F L12J=170 ∧ F R12J=192 ∧ F L12K=2 ∧ F R12K=18 := by
  have :=v.pos _ startL12;have :=v.pos _ startR12
  have :=follow v viaL12I; have :=follow v viaL12J
  have :=follow v viaR12I; have :=follow v viaR12J
  have :=v.give _ _ _ total12
  omega
end E612.Ash
