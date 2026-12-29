import OctetPieces
namespace E612.Octet
open Endpoint
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}

inductive Rate (r L x y z R p q w : Int) : Rat → Prop
 | inside {v : Rat} (i : Facet r L x y z R p q w v) :
      Rate r L x y z R p q w (baseSlope r p q w v)
 | exit (h : 24<p+q+w) : Rate r L x y z R p q w ((r:Rat)*((p:Rat)-w)/16)
 | flat (h : 24<p+q+w) : Rate r L x y z R p q w 0

theorem earns (s : Step r L x y z R p q w) (g : Rate r L x y z R p q w a) :
    a≤(cost r p q w:Rat) := by
  cases g with
  | inside i =>
    have := fromSlope (δ:=1) s.hr (by grind) (by rw [Rat.mul_one];exact dominance s i)
    unfold baseSlope;grind
  | exit h =>
    have := Rat.intCast_le_intCast.mpr (ramp s.hr (short s) rfl (by omega) s.hp s.hw)
    grind
  | flat h =>
    have t := Int.mul_nonneg (show 0≤r-1000 by have := s.hr;omega) (show 0≤p+q+w-24 by omega)
    have := s.hp;have := s.hw
    exact Rat.intCast_nonneg.mpr (by unfold cost;grind)

inductive Partition (r L x y z R p q w : Int) : Rat → Rat → Prop
 | forward {v e : Rat} (t : Rate r L x y z R p q w v) (s : 0≤e) :
    Partition r L x y z R p q w e (e*v)
 | backward {v e : Rat} (t : Rate r R z y x L w q p v) (s : 0≤e) :
    Partition r L x y z R p q w e (e*v)
 | append {u v d f : Rat} (i : Partition r L x y z R p q w u d)
    (j : Partition r L x y z R p q w v f) :
    Partition r L x y z R p q w (u+v) (d+f)

theorem sumBounds (s : Step r L x y z R p q w) (g : Partition r L x y z R p q w a d) :
    d≤a*(cost r p q w:Rat) := by
  induction g with
  | forward i k => exact Rat.mul_le_mul_of_nonneg_left (earns s i) k
  | backward i k =>
    rw [show cost r p q w=cost r w q p by unfold cost;grind]
    exact Rat.mul_le_mul_of_nonneg_left (earns (flip s) i) k
  | append _ _ i j => grind

def splitAll (r : Int) (f : Price) := ∀ {L x y z R p q w : Int},
    Step r L x y z R p q w → Partition r L x y z R p q w 1 (f x L-f R z)

theorem combine {f : Price} (light : limit r f) (s : splitAll r f) : transfer r f := by
  refine ⟨light,?_⟩
  intro L x y z R p q w v
  have := sumBounds v (s v)
  grind

open HalfCore
theorem lower {f : Price} {a u : HalfCore.Seq} {n : Nat}
    (light : limit r f) (s : splitAll r f) (hr : 1000≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=8*(3*r-1)+u (i+1))
    (cc : Checks r a u) : r*8*n≤total a 0 n :=
  eight (combine light s) hr pos pa pu ha hu tr cc
end E612.Octet
