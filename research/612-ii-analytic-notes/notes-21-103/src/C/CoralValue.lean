import CoralShort
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem lowEntry (s : Step r L x y z R p q w) (a : p+q+w≤26) (d : 6*r+6*L-18<x) :
    15≤q ∧ p=25-q ∧ w=1 := by
  have :=s.hw;have :=s.hp;have :=s.hL;have :=s.hr
  have q0 : 15≤q := by have :=quietLocation s (by omega);omega
  by_cases c : p≤24-q
  · have :=frontMax (k:=24-q) s c (by omega) (by omega)
    rcases (show q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  omega

theorem extreme (s : Step r L x y z R 10 15 1) (d : 6*r+6*L-18<x) :
    778050≤V3 r R z-V2 r x L := by
  have :=s.first;have :=s.right;have :=s.left;have :=s.triple;have :=s.hr;have :=s.hL
  have u : V2 r x L≤15625*X2 x L := by unfold V2 two one;omega
  have f : 4*X3 R z≤423*r := by unfold X3;omega
  unfold V3
  rw [plain3 s.hr f]
  unfold X2 at u
  unfold X3 f3;omega

theorem share (s : Step r L x y z R p q w) (a : p+q+w≤26) (hi : L≤x) :
    778050*(27-p-q-w)≤shell r R z-shell r x L := by
  have h:=climbFull s a hi
  have :=s.right;have :=s.left;have :=s.hL
  by_cases c : x≤6*r+6*L-18
  · rw [face3 (by omega) c];unfold shell;omega
  obtain ⟨q0,hp,hw⟩:=lowEntry s a (by omega)
  have :=face2 (by omega) (below s a q0)
  by_cases l : q=15
  · subst q;subst w;rw [show p=10 by omega] at s
    have :=extreme s (by omega);unfold shell;omega
  have d2 : 778050*(27-p-q-w)≤V2 r R z-V2 r x L := by
    have d : 114*(27-p-q-w)≤X2 R z-X2 x L := by unfold X2;omega
    have :=climb2 (f2 r) (f1 r) (X:=X2 x L) (Y:=X2 R z) (by omega)
    unfold V2;omega
  unfold shell;omega

theorem joint (s : Step r L x y z R p q w) (hi : L≤x) :
    shell r x L-shell r R z ≤
    2343750*(p+q+w-27)+1565700*max 0 (27-p-q-w) := by
  by_cases a : 27≤p+q+w
  · have :=gain s a;omega
  have :=share s (by omega) hi;omega

theorem upperRoad (s : Road r upper x L A B i j) :
    shell r x L-shell r A B≤2343750*i+1565700*j := by
  induction s with
  | stop v => omega
  | move v s t ih => have :=joint s.toStep v;omega

theorem folded (hr : 16≤r) (g : Packed r x L A B i j) :
    shell r x L-shell r A B≤2343750*i+1565700*j :=
  upperRoad (restore hr g)

end E612.Coral
