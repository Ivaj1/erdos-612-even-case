import Core
/-!
Comparison across a moving support boundary. The function potential
is evaluated at the nonnegative part of D-11. The standing assumption
on a negative step is provided by the support integral in the note.
All state variables here use unscaled coordinates, including J.
-/
namespace E612.Moving
set_option maxHeartbeats 2200000
def gamma : Rat := 32/5
def slope : Rat := 11/26

structure Chart (u : Rat) (F : Rat → Rat) : Prop where
  dec : ∀ x y : Rat, 0≤x → x≤y →
     0≤F x-F y ∧ F x-F y≤slope*(y-x)

def Valid (u J mass : Rat) := u+gamma*mass≤J
def earned (J J' B : Rat) := J+gamma*B≤J'
variable {u J J' Jsharp d d' mass mass' g e x y k : Rat} {F : Rat → Rat}

-- The actual and virtual coordinates both receive the earned amount.
theorem keep (h : Valid u J mass) (a : earned J J' e)
    (b : mass'≤mass+e) : Valid u J' mass' := by
  unfold Valid earned gamma at *
  grind

theorem hit (c : Chart u F) (h : Valid u J mass) (f : mass≤F d)
    (a : earned J J' e) (s : earned J Jsharp e)
    (inc : g≤e) (lo : 0≤d') (order : d'≤d)
    (localBound : u+gamma*F d'≤Jsharp → g≤F d'-F d) :
    Valid u J' (mass+g) ∧ mass+g≤F d' := by
  have _ := c.dec d' d lo order
  have j : Valid u Jsharp (mass+g) := keep h s (by grind)
  refine ⟨keep h a (by grind),?_⟩
  by_cases b : mass+g≤F d'
  · exact b
  have w : u+gamma*F d'≤Jsharp := by
    unfold Valid gamma at *
    grind
  have := localBound w
  grind

theorem idle (c : Chart u F) (h : Valid u J mass) (f : mass≤F d)
    (b : J≤J') (lo : 0≤d') (order : d'≤d) :
    Valid u J' mass ∧ mass≤F d' := by
  have := c.dec d' d lo order
  unfold Valid at *
  grind

-- Future positive losses have already been subtracted on the left.
theorem pay (c : Chart u F) (h : Valid u J mass) (f : mass≤F d)
    (b : J≤J') (lo : 0≤d) (order : d≤d') :
    Valid u J' (mass-slope*(d'-d)) ∧ mass-slope*(d'-d)≤F d' := by
  have := c.dec d d' lo order
  unfold Valid gamma slope at *
  grind

theorem splitAxis (d d' : Rat) :
    let P := fun z : Rat => max 0 (z-11)
    let Z := fun z : Rat => min 11 (max (-11) z)
    d-d'=P d-P d'+(P (-d')-P (-d))+(Z d-Z d') ∧
    max 0 (d'-d)=max 0 (P d'-P d)+max 0 (P (-d)-P (-d'))+
      max 0 (Z d'-Z d) := by
  dsimp
  grind

theorem last (hr : 500≤x) :
    0<x/40-4-11/3-121/26 := by grind
end E612.Moving
