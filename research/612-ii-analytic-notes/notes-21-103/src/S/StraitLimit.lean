import StraitRay
import StraitTests
import StraitWalk
namespace E612.Strait
set_option maxHeartbeats 4400000

def Prices (P : Int → Int → Rat) : Prop :=
  (∀ d u, 0<d → u<19*size → 0≤P d u) ∧
  (∀ d u d' u', 0<d' → d'≤d → u≤u' → u'<19*size → P d' u'≤P d u) ∧
  ∀ p : Segment, segment p=true → (p.T:Rat)+P p.X p.Y ≤ P p.D p.U

theorem costTrace {P : Int → Int → Rat} {d u : Int} {s : List Segment}
    (h : Prices P) (a : 0<d) (b : u<19*size) (c : trace d u s=true) :
    (duration s:Rat) ≤ P d u := by
  induction s generalizing d u with
  | nil =>
    have := h.1 d u a b
    simp only [duration];grind
  | cons p s ih =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq] at c
    have e := c.1.2
    have j := h.2.2 p e
    simp only [segment,Bool.and_eq_true,decide_eq_true_eq] at e
    have v := ih (d:=p.X) (u:=p.Y) (by grind) (by grind) c.2
    have := h.2.1 d u p.D p.U (by grind) c.1.1.1 c.1.1.2 (by grind)
    rw [duration];grind

theorem blocked (k : Int) (g : 100≤k) (P : Int → Int → Rat) (h : Prices P) :
    let b:=2*(740*k-1)-Reef.tag (2000*k) (26321*k-12) (1358*k-1)
    10000000*(b:Rat)<(4000*k:Rat)*P 6422500000 12005000000 := by
  obtain ⟨_,u,_⟩:=amount k g
  obtain ⟨a,_,t,_⟩ := obstruction
  have b0 := costTrace h (by decide) (by unfold size;decide) a
  rw [t] at b0
  have := Rat.intCast_le_intCast.mpr g
  have := Rat.intCast_le_intCast.mpr u
  have := Rat.mul_le_mul_of_nonneg_left b0 (show 0≤(k:Rat) by grind)
  dsimp only;grind

end E612.Strait
