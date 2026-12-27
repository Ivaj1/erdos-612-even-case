import Std
/-!
Erdős 612(ii). A two-window obstruction to a restricted Strip price.
Uses Lean 4.37.1 and Std only. Contact and Frame reproduce the v29
predicates. The implication from the exact word theorem is not imported.
-/
namespace Radial
set_option maxHeartbeats 2800000
def contact (k x y z p q w : Nat) :=
  let m := (y-1)/q+1
  m ≤ k ∧ y + (x-(k-m)*p) + (z-(k-m)*w) ≤ m*q

def Frame (r d x y z p q w : Nat) :=
  let l := d+p-(x+y)
  let h := d+w-(y+z)
  0<x ∧ x≤2*d ∧ 0<y ∧ y≤2*d ∧ 0<z ∧ z≤2*d ∧
  0<p ∧ 0<q ∧ 0<w ∧ x+y+z=d+q ∧ 0<l ∧ l≤2*d ∧ 0<h ∧ h≤2*d ∧
  contact (2*r) l x y (d+l+x) p q ∧ contact (2*r) x y z p q w ∧
  contact (2*r) y z h q w (d+h+z)

def lit (r d a b : Nat) := a+b+9 < 14*r ∧ 2*a+b < d ∧ a+2*b < d

def RealRun (r d L x y z R p q w : Nat) :=
  0<p ∧ 0<q ∧ 0<w ∧ L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧
  x*q+y*p ≤ 2*r*p*q ∧ y*w+z*q ≤ 2*r*q*w ∧
  lit r d L x ∧ lit r d z R ∧ 0<L ∧ 0<x ∧ 0<z ∧ 0<R ∧
  Frame r d x y z p q w

private theorem padded (d a b r m : Nat) (hm : m < 2*r) :
    a - (2*r-m)*(d+a+b) = 0 := by
  have hn := Nat.mul_le_mul_right (d+a+b) (show 1 ≤ 2*r-m by omega)
  omega

private theorem seedRun (h : Nat) (hh : 69 ≤ h) :
    let a := 6*(h/2)
    let d := 27*h+126
    RealRun (h+5) d (a-8) a (d+14-2*a) a (a-8) 6 14 6 := by
  dsimp only
  let a := 6*(h/2)
  let d := 27*h+126
  have pad := padded d (a-8) a (h+5) ((a-1)/6+1) (by unfold a; omega)
  have he : d+6-(a+(d+14-2*a))=a-8 := by unfold a d; omega
  have he' : d+6-(d+14-2*a+a)=a-8 := by unfold a d; omega
  unfold RealRun Frame lit contact
  dsimp only
  unfold d a at *
  rw [he, he', pad]
  clear pad he he'
  repeat' apply And.intro
  all_goals omega

private theorem nextRun (h T : Nat) (hh : 69 ≤ h)
    (lo : 6*h-1 ≤ T) (hi : T ≤ 13*h-15) :
    ∃ x z : Nat, x+z=T ∧ 3 ≤ z ∧ 14 ≤ x ∧
      5*T+12*h ≤ 7*(x-(z-2))+142 ∧
      RealRun (h+5) (27*h+126) (z-2) x (27*h+140-T) z (x-13) 12 14 1 := by
  let k := (T+h)/14
  let z := min k (max 3 (T-12*k))
  let x := T-z
  let y := 27*h+140-T
  let d := 27*h+126
  have bk : 3 ≤ k ∧ k ≤ h-2 ∧ 14*k ≤ T+h ∧ T+h ≤ 14*k+13 := by unfold k; omega
  have bz : 3 ≤ z ∧ z ≤ k ∧ x+z=T ∧ 14 ≤ x ∧ x ≤ 12*k+11 ∧
      5*T+12*h ≤ 7*(x-(z-2))+142 ∧ (x ≤ 12*k ∨ z=k) := by
    unfold x z; omega
  have my : (y-1)/14+1=2*(h+5)-k := by unfold y; omega
  have px := padded d (z-2) x (h+5) ((x-1)/12+1) (by omega)
  have pz := padded d (x-13) z (h+5) ((z-1)/1+1) (by omega)
  have he : d+12-(x+y)=z-2 := by unfold d y; omega
  have he' : d+1-(y+z)=x-13 := by unfold d y; omega
  refine ⟨x,z,bz.2.2.1,bz.1,bz.2.2.2.1,bz.2.2.2.2.2.1,?_⟩
  unfold RealRun Frame lit contact
  dsimp only
  unfold d y at *
  rw [he, he', px, pz, my]
  clear px pz he he' my
  generalize hx : x = X, hz : z = Z, hk : k = K at *
  clear hx hz hk
  have bx : (X-1)/12+1 ≤ K ∨ (Z=K ∧ (X-1)/12+1=K+1) := by omega
  have e : (Z-1)/1+1=Z := by omega
  rw [e]
  repeat' apply And.intro
  all_goals omega

private theorem propagation (a d u v : Rat)
    (ha : 605 ≤ a) (hd : a ≤ 7*d) (hu : 0 ≤ u)
    (hm : (d-15)*u ≤ d*v) :
    0 ≤ v ∧ (a-55)*(a-55)*u ≤ a*a*v := by
  have hp : 0 < d := by grind
  have hd' : 0 ≤ d-15 := by grind
  have hx := Rat.mul_nonneg hd' hu
  have hv : 0 ≤ v := by
    apply Rat.le_of_mul_le_mul_left (c := d) _ hp
    grind
  have hy := Rat.mul_nonneg (show 0 ≤ a from by grind) (show 0 ≤ 5*a-3025 from by grind)
  have hz := Rat.mul_le_mul_of_nonneg_right hd (show 0 ≤ 110*a-3025 from by grind)
  have hw : d*((a-55)*(a-55)) ≤ (d-15)*(a*a) := by grind
  have hf := Rat.mul_le_mul_of_nonneg_right hw hu
  have hg := Rat.mul_le_mul_of_nonneg_left hm (Rat.mul_nonneg (show 0 ≤ a from by grind) (show 0 ≤ a from by grind))
  refine ⟨hv, Rat.le_of_mul_le_mul_left (c := d) ?_ hp⟩
  grind


/-- This price equals 16 G where F = 2 r (r+1) G in Strip notation. -/
def price (f : Nat → Rat) (a b : Nat) := ((a:Rat) - b)*f (a+b)

/-- We use only one side of one of three reserve bounds and two moves.
All payments are weakened, dropping the additional negative fee. -/
structure Weak (r d : Nat) (f : Nat → Rat) : Prop where
  size : ∀ a b, 2*a+b+34 ≤ d → price f a b ≤ (d-(2*a+b+34) : Nat)
  seed : ∀ L x y z R, RealRun r d L x y z R 6 14 6 →
    price f R z - price f x L ≤ -16
  step : ∀ L x y z R, RealRun r d L x y z R 12 14 1 →
    price f R z - price f x L ≤ 0

def base (h : Nat) := 12*(h/2)-8
def radius (h s : Nat) := 5*s+12*h-132

private theorem start (h : Nat) (hh : 69 ≤ h) (f : Nat → Rat)
    (H : Weak (h+5) (27*h+126) f) : 1 ≤ f (base h) := by
  let a := 6*(h/2)
  have he : a-8+a = base h := by unfold a base; omega
  have he' : a+(a-8) = base h := by omega
  have h8 : ((a-8:Nat):Rat)+8=a := by
    have e : (a-8)+8 = a := by unfold a; omega
    rw [← Rat.natCast_ofNat (a:=8), ← Rat.natCast_add, e]
  have hs := H.seed _ _ _ _ _ (seedRun h hh)
  unfold price at hs
  unfold a at *
  rw [he, he', show (((6*(h/2)-8:Nat):Rat) - (6*(h/2):Nat)) = -8 by grind,
     show (((6*(h/2):Nat):Rat)- (6*(h/2)-8:Nat))=8 by grind] at hs
  grind

private theorem jump (h s : Nat) (hh : 69 ≤ h) (f : Nat → Rat)
    (H : Weak (h+5) (27*h+126) f)
    (lo : base h ≤ s) (hi : s+11 ≤ 13*h-17) (hu : 0 ≤ f s) :
      0 ≤ f (s+11) ∧
      (radius h s : Rat)*radius h s*f s ≤
        (radius h (s+11) : Rat)*radius h (s+11)*f (s+11) := by
  unfold base at lo
  obtain ⟨x,z,eq,hz,hx,bd,run⟩ := nextRun h (s+13) hh (by omega) (by omega)
  let d := x-(z-2)
  have hd : d+z=x+2 := by unfold d; omega
  have hm := H.step _ _ _ _ _ run
  unfold price at hm
  rw [show (x-13)+z=s by omega, show x+(z-2)=s+11 by omega] at hm
  have de : (d:Rat)+z=(x:Rat)+2 := by
    have hh' := congrArg (fun n : Nat => (n:Rat)) hd
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using hh'
  have nx : ((x-13:Nat):Rat)+13=x := by
    rw [← Rat.natCast_ofNat (a:=13), ← Rat.natCast_add, show x-13+13=x by omega]
  have nz : ((z-2:Nat):Rat)+2=z := by
    rw [← Rat.natCast_ofNat (a:=2), ← Rat.natCast_add, show z-2+2=z by omega]
  have move : ((d:Rat)-15)*f s ≤ (d:Rat)*f (s+11) := by
    rw [show (d:Rat)-15=((x-13:Nat):Rat)-z by grind,
        show (d:Rat)=(x:Rat)-((z-2:Nat):Rat) by grind]
    grind
  have ha : 605 ≤ radius h (s+11) := by unfold radius; omega
  have hb : radius h (s+11) ≤ 7*d := by unfold radius d; omega
  have hc : radius h s + 55 = radius h (s+11) := by unfold radius; omega
  have ha' := Rat.natCast_le_natCast.mpr ha
  have hb' := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_ofNat] at ha'
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at hb'
  have hp := propagation _ _ _ _ ha' hb' hu move
  have hc' : (radius h (s+11) : Rat) - 55 = radius h s := by
    rw [← hc,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  rw [hc'] at hp
  exact hp

private theorem along (h n : Nat) (hh : 69 ≤ h) (f : Nat → Rat)
    (H : Weak (h+5) (27*h+126) f) (hi : base h+11*n ≤ 13*h-17) :
    let a := (radius h (base h) : Rat)
    let s := base h + 11*n
    let b := (radius h s : Rat)
    0 ≤ f s ∧ a*a ≤ b*b*f s := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    have h1 := start h hh f H
    have m : 0 ≤ (radius h (base h) : Rat) := Rat.natCast_nonneg
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.mul_nonneg m m)
    constructor <;> grind
  | succ n ih =>
    have prev := ih (by omega)
    rw [show base h + 11*(n+1)=base h + 11*n+11 by omega]
    have step := jump h (base h+11*n) hh f H (by omega) (by omega) prev.1
    exact ⟨step.1,Rat.le_trans prev.2 step.2⟩

private theorem close (a b u w c : Rat) (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 2*a)
    (hu : 0 ≤ u) (hp : a*a ≤ b*b*u)
    (hw : 0 ≤ w) (hc : 4*c < w) (bd : w*u ≤ c) : False := by
  have he := Rat.mul_nonneg (show 0 ≤ 2*a-b by grind) (show 0 ≤ 2*a+b by grind)
  have he' := Rat.mul_le_mul_of_nonneg_right (show b*b ≤ 4*(a*a) by grind) hu
  have lower : 1 ≤ 4*u := by
    apply Rat.le_of_mul_le_mul_left (c := a*a) _ (Rat.mul_pos ha ha)
    grind
  have := Rat.mul_le_mul_of_nonneg_left lower hw
  grind

/-- No arbitrary radial coefficient can pay even these exact-contact moves. -/
theorem obstruction (r : Nat) (hr : 74 ≤ r) :
    ¬ ∃ f, Weak r (9*(3*r-1)) f := by
  rintro ⟨f,H⟩
  let h := r-5
  have hh : 69 ≤ h := by unfold h; omega
  have Hw : Weak (h+5) (27*h+126) f := by
    rw [show h+5=r by unfold h; omega,
        show 27*h+126=9*(3*r-1) by unfold h; omega]
    exact H
  let n := (13*h-17-base h)/11
  let s := base h+11*n
  have rangeS : 13*h-27 ≤ s ∧ s ≤ 13*h-17 := by unfold s n base; omega
  have data := along h n hh f Hw rangeS.2
  have ha : 0 < radius h (base h) := by unfold radius base; omega
  have hb : radius h s ≤ 2 * radius h (base h) := by unfold radius base; omega
  have hb' := Rat.natCast_le_natCast.mpr hb
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at hb'
  let c := 27*h+126-(2*(s-1)+1+34)
  have hc : 4*c < s-2 := by unfold c; omega
  have hc' := Rat.natCast_lt_natCast.mpr hc
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at hc'
  have bd := Hw.size (s-1) 1 (by omega)
  unfold price at bd
  have sub : ((s-1:Nat):Rat) - (1:Nat) = ((s-2:Nat):Rat) := by
    rw [show s-1=(s-2)+1 by omega, Rat.natCast_add]
    grind
  rw [show s-1+1=s by omega, sub] at bd
  exact close _ _ _ _ _ (Rat.natCast_pos.mpr ha) Rat.natCast_nonneg hb'
    data.1 data.2 Rat.natCast_nonneg hc' bd

#print axioms obstruction
end Radial
