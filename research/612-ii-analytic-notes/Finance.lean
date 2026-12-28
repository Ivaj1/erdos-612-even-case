import Reach
/-!
A segment carries a single pair of thresholds. A profile is required
only on negative steps that actually satisfy the two thresholds.
The cutoffs may be chosen after summing all losses. Units for k and
taxes are respectively r and 52 times the normalized quantities.
-/
namespace E612.Drift
open Seams Bands Adaptive
set_option maxHeartbeats 4500000
variable {r L x y z R p q w A B C H m k i j t u v : Int} {f : Int → Rat}

inductive Segment (r : Int) : Int → Int → Int → Int → Int → Int → Int → Int → Prop where
  | nil (A B : Int) : Segment r A B A B 0 0 0 0
  | cons {L x y z R p q w C H k i j t : Int} (a : Step r L x y z R p q w)
      (tail : Segment r R z C H k i j t) :
      Segment r x L C H (cost r p q w + k)
        (leave r x L R z+i) (leave r z R L x+j) (tax r x L R z (p+q+w-27)+t)

theorem bounds (a : Segment r A B C H k i j t) :
    0≤i ∧ 0≤j ∧ 0≤t ∧ J r A B-i≤J r C H ∧ J r H C-j≤J r B A := by
  induction a with
  | nil => omega
  | cons s b ih => unfold tax leave; omega

structure Axis (r u v : Int) (f : Int → Rat) : Prop where
  hr : 231≤r
  slope : ∀ i j, i≤j → 0≤f j-f i ∧ 26*(f j-f i)≤11*((j:Rat)-i)
  catchStep : ∀ {L x y z R p q w : Int}, Step r L x y z R p q w → p+q+w<27 →
      u≤J r x L → v≤J r z R → f (R-z)-f (x-L) ≤ (p:Rat)+q+w-27

theorem one (a : Step r L x y z R p q w) (b : Axis r u v f)
    (l : u≤J r x L) (d : v≤J r z R) (h : m=p+q+w-27) :
    52*(f (R-z)-f (x-L))+(leave r x L R z:Rat)+leave r z R L x≤
    52*(m:Rat)+tax r x L R z m := by
  have e := congrArg (fun i : Int => (i:Rat)) h
  by_cases g : p+q+w<27
  · have := b.catchStep a g l d
    have := advance a (by omega)
    have := advance (flip a) (by omega)
    rw [show leave r x L R z=0 by unfold leave; omega,
        show leave r z R L x=0 by unfold leave; omega,h,free a (by omega)]
    grind
  have s : 26*(f (R-z)-f (x-L)) ≤ 11*(max 0 (R-z-(x-L)):Int) := by
    by_cases q : x-L≤R-z
    · rw [show max 0 (R-z-(x-L))=R-z-(x-L) by omega]
      have := (b.slope _ _ q).2
      grind
    rw [show max 0 (R-z-(x-L))=0 by omega]
    have := (b.slope (R-z) (x-L) (by omega)).1
    grind
  have := Rat.intCast_le_intCast.mpr (show
    leave r x L R z+leave r z R L x+22*max 0 (R-z-(x-L))≤52*m+tax r x L R z m by
      unfold tax; omega)
  grind

theorem carry (a : Segment r A B C H k i j t) (b : Axis r u v f)
    (l : u≤J r A B-i) (d : v≤J r H C-j) :
    13*(base r f (C-H)-base r f (A-B))+(3*(r:Rat)-1)*(i+j: Int) ≤
      156*(k:Rat)+(3*(r:Rat)-1)*t := by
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

def marginR (r : Int) : Rat := 6*(r:Rat)/125-431/39
theorem positive (hr : 231≤r) : 0<marginR r := by
  have := Rat.intCast_le_intCast.mpr hr
  unfold marginR; grind

-- The entrance hypotheses come from the rational area bound.
theorem amortize (a : Segment r A B C H k i j t) (b : Axis r u v f)
    (l : u≤J r A B-i) (d : v≤J r H C-j)
    (c : 13*base r f (A-B)+(3*(r:Rat)-1)*(52*marginR r-i)≤13*(r:Rat)*slack r A B)
    (e : -13*base r f (C-H)+(3*(r:Rat)-1)*(52*marginR r-j)≤13*(r:Rat)*slack r C H) :
    (3*(r:Rat)-1)*(104*marginR r-t)≤
      13*((r:Rat)*slack r A B+12*(k:Rat)+r*slack r C H) := by
  have := carry a b l d
  grind

def ceilingF (r A B : Int) : Rat :=
   (840*(27*(r:Rat)-2*((A:Rat)+B))+(b840 r (A+B):Rat))/(840*12)
def room (r A B : Int) (t : Rat) :=
  -3*(r:Rat)*slack r A B+
    12*((A:Rat)-B)+12*(3*(r:Rat)-1)*(t+marginR r)
theorem allowance (a : Step r L x y z R p q w) (s : p+q+w≤27)
    (hr : 231≤r) {t : Rat}
    (z0 : x<L → t≤0)
    (c : L≤x → t≤ceilingF r x L-6*(r:Rat)/125+44/13) :
    room r x L t≤0 := by
  have := Rat.intCast_le_intCast.mpr hr
  have ⟨g,_,h⟩ := line a s
  have := Rat.intCast_le_intCast.mpr h
  have k : r-48≤Bands.slack r x L := by
    have := a.hx
    have := a.hL
    unfold Bands.slack room2; omega
  have := Rat.intCast_le_intCast.mpr k
  have h0 : 0≤3*(r:Rat)-1 := by grind
  by_cases b : L≤x
  · have j := Rat.intCast_le_intCast.mpr (entry a s b).2.2.2
    have h1 : ceilingF r x L≤(Bands.slack r x L:Rat)/12+4 := by
      unfold ceilingF; grind
    have h2 : t+marginR r≤(Bands.slack r x L:Rat)/12-11/3 := by
      have := c b
      unfold marginR; grind
    have := Rat.mul_le_mul_of_nonneg_left h2 h0
    unfold room; grind
  have h1 : t+marginR r≤(Bands.slack r x L:Rat)/12-11/3 := by
    have := z0 (by omega)
    unfold marginR; grind
  have := Rat.mul_le_mul_of_nonneg_left h1 h0
  unfold room; grind

theorem paid (a : Segment r A B C H k i j t) (b : Axis r u v f)
    (l : u≤J r A B-i) (d : v≤J r H C-j)
    (c : room r A B (f (A-B)-(i:Rat)/52)≤0)
    (e : room r H C (-f (C-H)-(j:Rat)/52)≤0) :
    (3*(r:Rat)-1)*(104*marginR r-t)≤
      13*((r:Rat)*slack r A B+12*(k:Rat)+r*slack r C H) := by
  have h : slack r H C=slack r C H := by unfold slack room2; omega
  unfold room at *
  rw [h] at e
  apply amortize a b l d <;> unfold base <;> grind

theorem count (hr : 231≤r) {n l h : Int} (hn : 0≤n) (hl : 0≤l)
    (ht : t≤278*n) (hh : h≤17*r*l)
    (b : (3*(r:Rat)-1)*(104*marginR r-t)<13*(h:Rat)) :
    104*marginR r<278*(n:Rat)+74*l ∧ 0<n+l := by
  have := Rat.intCast_le_intCast.mpr hr
  have := Rat.intCast_le_intCast.mpr hn
  have := Rat.intCast_le_intCast.mpr hl
  have := Rat.intCast_le_intCast.mpr hh
  have := Rat.intCast_le_intCast.mpr (Seams.nn (show 0≤r-231 by omega) hl)
  have := Rat.intCast_le_intCast.mpr ht
  have k : 104*marginR r<278*(n:Rat)+74*l := by
    by_cases z : 104*marginR r<278*(n:Rat)+74*l
    · exact z
    have := Rat.mul_le_mul_of_nonneg_left (show 278*(n:Rat)+74*l≤104*marginR r by grind)
      (show 0≤3*(r:Rat)-1 by grind)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr ht)
      (show 0≤3*(r:Rat)-1 by grind)
    grind
  have := positive hr
  refine ⟨k,?_⟩
  by_cases z : 0<n+l
  · exact z
  have := Rat.intCast_le_intCast.mpr (show n+l≤0 by omega)
  grind
end E612.Drift
