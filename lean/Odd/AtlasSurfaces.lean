import Odd.AtlasWalk
import Odd.CrossNineTrace
import Odd.StripTrace
import Odd.AtlasRowsEight
import Odd.AtlasRowsNine
import Odd.AtlasRowsMiddle
import Odd.AtlasBoundEight
import Odd.AtlasBoundNine
import Odd.AtlasBoundMiddle
/-! Unconditional witnesses of the three slope and trace certificates. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 960000
variable {fs : List T} {x z a b : ℚ}

theorem eight_ctl (h : guard eight (loc x z) a b) : Cross.Control x z a b := by
  rcases h with d|e
  · left
    intro i j k v
    have m : Pass eight (loc x z) i j k := by
      refine ⟨v.prev,v.mid,v.last,?_,?_,?_,?_⟩
      · intro w
        have u := v.ne w
        norm_num [eight]
        omega
      · simpa only [G,e1,H,eight,loc,show 3*193-1=578 by decide,
          Nat.cast_ofNat,show (3:ℚ)*8=24 by norm_num,Cross.gate] using v.one
      · simpa only [G,e1,H,eight,loc,show 3*193-1=578 by decide,
          Nat.cast_ofNat,show (3:ℚ)*8=24 by norm_num,Cross.gate] using v.two
      · simpa only [J,e3,H,eight,loc,show 3*193-1=578 by decide,
          Nat.cast_ofNat,show (3:ℚ)*8=24 by norm_num,Cross.joint] using v.both
    simpa only [eight,Nat.cast_ofNat,show (3:ℚ)*8=24 by norm_num] using d m
  · right
    simpa [cut,eight,loc] using e

theorem eight_surface (h : Sheet eight fs) : Cross.Surface (pot fs) := by
  constructor
  · intro x z hx hz
    by_cases v : pot fs x z=0
    · simp [v]
    have e := (h.budget hx hz v).1
    apply le_trans _ (le_max_right _ _)
    simpa [lim,eight,loc] using e
  · intro x z u v hx hz hu hv
    have conv {l k : ℚ} (e : Walk eight (pot fs) x z u v l k) : Cross.Trace (pot fs) x z u v l k := by
      induction e with
      | piece lo ord hi ctl tang => exact .piece lo ord hi (eight_ctl ctl) tang
      | join _ _ one two => exact .join one two
    exact conv (h.walk hx hz hu hv)

theorem eightSurface : ∃ P, Cross.Surface P :=
  ⟨_,eight_surface (certified_sheet (s:=eight) (p:=eightPatch) (hints:=eightHints)
    (.inl rfl) eightChecked.2 eightFinite eightBoundary)⟩

theorem nine_ctl (h : guard nine (loc x z) a b) : Cross.Nine.Control x z a b := by
  rcases h with d|e
  · left
    intro i j k v
    have m : Pass nine (loc x z) i j k := by
      refine ⟨v.prev,v.mid,v.last,?_,?_,?_,?_⟩
      · intro w
        have u := v.ne w
        norm_num [nine]
        omega
      · simpa only [G,e1,H,nine,loc,show 3*3000-1=8999 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Cross.Nine.gate] using v.one
      · simpa only [G,e1,H,nine,loc,show 3*3000-1=8999 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Cross.Nine.gate] using v.two
      · simpa only [J,e3,H,nine,loc,show 3*3000-1=8999 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Cross.Nine.joint] using v.both
    simpa only [nine,Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num] using d m
  · right
    simpa [cut,nine,loc] using e

theorem nine_surface (h : Sheet nine fs) : Cross.Nine.Surface (pot fs) := by
  constructor
  · intro x z hx hz v
    simpa [safe,lim,lim',nine,loc] using h.budget hx hz v
  · intro x z u v hx hz hu hv
    have conv {l k : ℚ} (e : Walk nine (pot fs) x z u v l k) : Cross.Nine.Trace (pot fs) x z u v l k := by
      induction e with
      | piece lo ord hi ctl tang => exact .piece lo ord hi (nine_ctl ctl) tang
      | join _ _ one two => exact .join one two
    exact conv (h.walk hx hz hu hv)

theorem nineSurface : ∃ P, Cross.Nine.Surface P :=
  ⟨_,nine_surface (certified_sheet (s:=nine) (p:=ninePatch) (hints:=nineHints)
    (.inr (.inl rfl)) nineChecked.2 nineFinite nineBoundary)⟩

theorem middle_ctl (h : guard middle (loc x z) a b) : Strip.Control x z a b := by
  rcases h with d|e
  · left
    intro i j k v
    have m : Pass middle (loc x z) i j k := by
      refine ⟨v.prev,v.mid,v.last,?_,?_,?_,?_⟩
      · intro w
        have u := v.ne w
        norm_num [middle]
        omega
      · simpa only [G,e1,H,middle,loc,show 3*1600-1=4799 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Strip.gate] using v.one
      · simpa only [G,e1,H,middle,loc,show 3*1600-1=4799 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Strip.gate] using v.two
      · simpa only [J,e3,H,middle,loc,show 3*1600-1=4799 by decide,
          Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num,Strip.joint] using v.both
    simpa only [middle,Nat.cast_ofNat,show (3:ℚ)*9=27 by norm_num] using d m
  · right
    simpa [cut,middle,loc] using e

theorem middle_surface (h : Sheet middle fs) : Strip.Surface (pot fs) := by
  constructor
  · intro x z hx hz v
    simpa [safe,lim,lim',middle,loc] using h.budget hx hz v
  · intro x z u v hx hz hu hv
    have conv {l k : ℚ} (e : Walk middle (pot fs) x z u v l k) : Strip.Trace (pot fs) x z u v l k := by
      induction e with
      | piece lo ord hi ctl tang => exact .piece lo ord hi (middle_ctl ctl) tang
      | join _ _ one two => exact .join one two
    exact conv (h.walk hx hz hu hv)

theorem middleSurface : ∃ P, Strip.Surface P :=
  ⟨_,middle_surface (certified_sheet (s:=middle) (p:=middlePatch) (hints:=middleHints)
    (.inr (.inr rfl)) middleChecked.2 middleFinite middleBoundary)⟩
end E612.Odd.Cross.Strip.Mesh
