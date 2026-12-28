import Center
namespace E612.Center
open Seams Drift Bands Adaptive
set_option maxHeartbeats 4000000
variable {r L x y z R p q w A B C H m k i j t u v : Int} {f : Int → Rat}
structure Panel (r u v : Int) (f : Int → Rat) : Prop where
  hr : 71≤r
  slope : ∀ i j, i≤j → 0≤f j-f i ∧ 26*(f j-f i)≤11*((j:Rat)-i)
  catchStep : ∀ {L x y z R p q w : Int}, Step r L x y z R p q w → p+q+w<27 →
      u≤J r x L → v≤J r z R → f (R-z)-f (x-L) ≤ (p:Rat)+q+w-27

theorem one (a : Step r L x y z R p q w) (b : Panel r u v f)
    (l : u≤J r x L) (d : v≤J r z R) (h : m=p+q+w-27) :
    122*(f (R-z)-f (x-L))+(leave r x L R z:Rat)+leave r z R L x≤
    122*(m:Rat) := by
  have e := congrArg (fun i : Int => (i:Rat)) h
  by_cases g : p+q+w<27
  · have := b.catchStep a g l d
    have := advance a (by omega)
    have := advance (flip a) (by omega)
    rw [show leave r x L R z=0 by unfold leave; omega,
        show leave r z R L x=0 by unfold leave; omega,h]
    grind
  have s : 26*(f (R-z)-f (x-L)) ≤ 11*(max 0 (R-z-(x-L)):Int) := by
    by_cases q : x-L≤R-z
    · rw [show max 0 (R-z-(x-L))=R-z-(x-L) by omega]
      have := (b.slope _ _ q).2
      grind
    rw [show max 0 (R-z-(x-L))=0 by omega]
    have := (b.slope (R-z) (x-L) (by omega)).1
    grind
  have := Rat.intCast_le_intCast.mpr (show 0≤max 0 (R-z-(x-L)) by omega)
  have := Rat.intCast_le_intCast.mpr (show
    leave r x L R z+leave r z R L x+52*max 0 (R-z-(x-L))≤122*m by
      by_cases b0 : 1≤m
      · exact allSteps a h b0
      have := free a (by omega)
      have := (minimum_cap a).1 (by omega)
      have := a.left
      have := a.right
      have := advance a (by omega)
      have := advance (flip a) (by omega)
      unfold leave; omega)
  grind

theorem carry (a : Segment r A B C H k i j t) (b : Panel r u v f)
    (l : u≤J r A B-i) (d : v≤J r H C-j) :
    61*(base r f (C-H)-base r f (A-B))+2*(3*(r:Rat)-1)*(i+j: Int) ≤
      732*(k:Rat) := by
  have := Rat.intCast_le_intCast.mpr b.hr
  have h : 0≤3*(r:Rat)-1 := by grind
  induction a with
  | nil => grind
  | @cons L x y z R p q w C H k i j t s b' ih =>
    obtain ⟨hi,hj,_,_,rj⟩ := bounds b'
    have a0 : 0≤leave r z R L x := by unfold leave; omega
    have a1 : 0≤leave r x L R z := by unfold leave; omega
    have l1 : u≤J r R z-i := by unfold leave at l; omega
    have hy := ih l1 (by omega)
    have c := Rat.mul_le_mul_of_nonneg_left (one s b (by omega) (by omega) rfl) h
    have hl := congrArg (fun i : Int => (i:Rat)) s.left
    have hd := congrArg (fun i : Int => (i:Rat)) s.right
    unfold base cost at *
    grind


def reserve (r A B : Int) : Rat :=
  (2*(27*(r:Rat)-2*((A:Rat)+B))+(max 0 (2*(A+B)-15*r):Int))/24
def gain (r : Int) : Rat := 13*(r:Rat)/100-475/52
def safe (r A B : Int) (w : Rat) :=
  4*((A:Rat)-B)+4*(3*(r:Rat)-1)*(w+gain r)≤(r:Rat)*slack r A B
theorem margin (hr : 71≤r) : 0<gain r := by
  have := Rat.intCast_le_intCast.mpr hr
  unfold gain; grind

theorem entrance (a : Step r L x y z R p q w) (s : p+q+w<27) (hr : 71≤r)
    {w0 : Rat} (l : x<L → w0≤0)
    (j : L≤x → w0≤reserve r x L-13*(r:Rat)/100+44/13) :
    safe r x L w0 := by
  have := Rat.intCast_le_intCast.mpr hr
  obtain ⟨b,h,_,g⟩ := cut a s hr
  have := Rat.intCast_le_intCast.mpr h
  have u : 10*r≤Bands.slack r x L := by
    have := a.hx
    have := a.hL
    have v := coordinate a s
    have y' := coordinate (flip a) (by omega)
    have := a.left
    have := a.hw
    have := (minimum_cap a).1 (by omega)
    unfold Bands.slack room2; omega
  have := Rat.intCast_le_intCast.mpr u
  have j0 : w0+gain r≤(slack r x L:Rat)/12-5/2 := by
    by_cases d : L≤x
    · have f := Rat.intCast_le_intCast.mpr (g d)
      have := j d
      unfold reserve gain at *
      grind
    have := l (by omega)
    unfold gain; grind
  have := Rat.mul_le_mul_of_nonneg_left j0 (show 0≤3*(r:Rat)-1 by grind)
  unfold safe; grind

theorem interior (a : Segment r A B C H k i j t) (b : Panel r u v f)
    (l : u≤J r A B-i) (d : v≤J r H C-j)
    (c : safe r A B (f (A-B)-(i:Rat)/122))
    (e : safe r H C (-f (C-H)-(j:Rat)/122)) :
    8*(3*(r:Rat)-1)*gain r≤(r:Rat)*slack r A B+12*(k:Rat)+r*slack r C H := by
  have h : slack r H C=slack r C H := by unfold slack room2; omega
  unfold safe at *
  rw [h] at e
  have := carry a b l d
  unfold base at *
  grind
end E612.Center
