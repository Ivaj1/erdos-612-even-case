import Seams
import ContactRuns
/-!
Mixed paths without an integer deficit, all ranks >=16.
The low-rank argument uses the exact contacts only on zero steps.
All costs multiplied by 12r. The variable H measures the residual
directional demand after charging the positive integer steps.
-/
namespace E612.Mixed
open Seams Contacts
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false

variable {r L x y z R p q w A B C F H M : Int}

def contactSides (r x z p q w : Int) :=
  ∃ i j : Int, x≤i*p ∧ z≤j*w ∧ sides p q w x z ((2*q-27)*r+9-q) i j

structure Live (r L x y z R p q w : Int) : Prop extends Step r L x y z R p q w where
  nonneg : 27≤p+q+w
  exactSide : p+q+w=27 → contactSides r x z p q w

theorem reverse (a : Live r L x y z R p q w) : Live r R z y x L w q p := by
  have := a.nonneg
  refine ⟨flip a.toStep,by omega,?_⟩
  intro m
  obtain ⟨i,j,hx,hz,u,v⟩ := a.exactSide (by omega)
  exact ⟨j,i,hz,hx,v,u⟩

abbrev ht (r q : Int) := if q=14 then r-5 else if q≤17 then r-2 else r-1

theorem caps (hi : r≤27) (a : Live r L x y z R p q w) (m : p+q+w=27) :
    14≤q ∧ x≤p*ht r q ∧ z≤w*ht r q ∧ x+L≤12*r-28 := by
  have j := (minimum_cap a.toStep).1 (by omega)
  have hr := a.hr
  have hp := a.hp
  have hw := a.hw
  obtain ⟨i,k,hx,hz,s⟩ := a.exactSide m
  have ub : (2*q-27)*r+9-q<(q-p-w)*(ht r q+1) := by
    rw [show q-p-w=2*q-27 by omega]
    unfold ht
    split
    · grind
    split <;> grind
  obtain ⟨b,c⟩ := round_caps p q w x z _ i k (ht r q) hp hw (by omega) hx hz s ub
  rw [Int.mul_comm (ht r q) p] at b
  rw [Int.mul_comm (ht r q) w] at c
  refine ⟨j,b,c,?_⟩
  have hl := a.left
  by_cases h : q=14
  · subst q
    simp only [ht,ite_true] at b c
    have := congrArg (fun l => l*(r-5)) (show p+w=13 by omega)
    -- For q=14 the sum bound here only needs the small rank range.
    grind
  by_cases h' : q=15
  · exact Int.le_trans (zero15 a.toStep m h').1 (by omega)
  have := zero16 a.toStep m (by omega)
  omega

def CheapPrefix (r A B H : Int) :=
  ∃ M : Int, 0≤M ∧ H+4*(3*r-1)*M≤54*r ∧
    H≤36*(A+B)-432*r+608+316*M ∧
    H≤4*(4*A+2*B-3*(14*r-24))-12*(r-17)*M

def highExit (r A B : Int) :=
  (11*(r-2)-25≤A ∧ A<11*(r-2) ∧ (r-2)-4≤B ∧ B≤r-2) ∨
  (10*(r-2)-17≤A ∧ B=2*(r-2))

theorem heavy (hi : r≤27) (a : Live r L x y z R p q w) (m : p+q+w=27)
    (u : CheapPrefix r x L H) (v : 0<H) :
    H≤4*(3*r-1) ∧ highExit r R z := by
  obtain ⟨j,b,c,t⟩ := caps hi a m
  have hr := a.hr
  have hp := a.hp
  have hw := a.hw
  have hl := a.left
  have hd := a.right
  obtain ⟨n,n0,nh,ns,na⟩ := u
  have n2 : 2≤n := by omega
  have n4 : n≤4 := by
    by_cases l : 5≤n
    · have := Seams.nn (show 0≤n-5 by omega) (show 0≤3*r-1 by omega)
      grind
    omega
  have h : 42*(r-2)<4*x+2*L ∧ (17≤r → 48*(r-2)-78<4*x+2*L) := by
    by_cases e : r=16
    · subst r; grind
    have := Seams.nn (show 0≤n-2 by omega) (show 0≤r-17 by omega)
    grind
  have q15 : q=15 := by
    by_cases f : q=14
    · subst q
      simp only [ht,ite_true] at b c
      have := Seams.nn (show 0≤12-p by omega) (show 0≤r-5 by omega)
      have := congrArg (fun i => i*(r-5)) (show p+w=13 by omega)
      grind
    by_cases l : 16≤q
    · have ww : 2*p+w≤21 := by omega
      have t1 : 2*x+z≤(2*p+w)*ht r q := by grind
      by_cases g : q≤17
      · rw [show ht r q=r-2 by unfold ht; rw [ite_eq_right f,ite_eq_left g]] at t1
        have := Int.mul_le_mul_of_nonneg_right ww (show 0≤r-2 by omega)
        omega
      rw [show ht r q=r-1 by unfold ht; rw [ite_eq_right f,ite_eq_right g]] at t1
      have := Int.mul_le_mul_of_nonneg_right (show 2*p+w≤17 by omega) (show 0≤r-1 by omega)
      omega
    omega
  subst q
  rw [show ht r 15=r-2 by unfold ht; simp] at b c
  have tu := congrArg (fun i => i*(r-2)) (show p+w=12 by omega)
  have pr : 10≤p := by
    by_cases u : p≤9
    · have := Int.mul_le_mul_of_nonneg_right u (show 0≤r-2 by omega)
      grind
    omega
  have top : 4*x+2*L≤46*(r-2)-8 := by
    have := Int.mul_le_mul_of_nonneg_right (show p≤11 by omega) (show 0≤r-2 by omega)
    grind
  constructor
  · by_cases e : r=16
    · subst r
      by_cases k : n≤3 <;> grind
    have := Seams.nn (show 0≤n-2 by omega) (show 0≤r-17 by omega)
    grind
  obtain ⟨i,k,xi,_,a1,_⟩ := a.exactSide m
  unfold highExit
  by_cases e : p=11
  · subst p
    rw [show w=1 by omega] at c hd
    left
    omega
  have : p=10 := by omega
  subst p
  rw [show w=2 by omega] at c hd
  right
  omega

theorem isolated (hi : r≤27) (a : Live r L x y z R p q w) (h : highExit r x L) :
    28≤p+q+w := by
  have hr := a.hr
  have hp := a.hp
  have hw := a.hw
  have hl := a.left
  have h0 := a.nonneg
  by_cases e : p+q+w=27
  · obtain ⟨j,b,c,_⟩ := caps hi a e
    unfold highExit at h
    have high : 10*(r-2)-17≤x := by omega
    by_cases k : 18≤q
    · rw [show ht r q=r-1 by unfold ht; rw [ite_eq_right (show q≠14 by omega),ite_eq_right (show ¬q≤17 by omega)]] at b
      have := Int.mul_le_mul_of_nonneg_right (show p≤8 by omega) (show 0≤r-1 by omega)
      omega
    by_cases t : q=14
    · subst q
      rw [show ht r 14=r-5 by unfold ht; simp] at b c
      have u : w≥2 := by
        by_cases m : w=1
        · subst w; omega
        omega
      by_cases k : w=2
      · subst w
        rw [show p=11 by omega] at b
        omega
      have := Int.mul_le_mul_of_nonneg_right (show p≤10 by omega) (show 0≤r-5 by omega)
      omega
    rw [show ht r q=r-2 by unfold ht; rw [ite_eq_right t,ite_eq_left (show q≤17 by omega)]] at b c
    have p9 : 9≤p := by
      by_cases m : p≤8
      · have := Int.mul_le_mul_of_nonneg_right m (show 0≤r-2 by omega)
        omega
      omega
    have w2 : 2≤w := by
      by_cases m : w=1
      · subst w
        have y0 := a.triple
        have v := a.last
        have q15 : q=15 := by omega
        subst q
        omega
      omega
    have p10 : 10≤p := by
      by_cases m : p=9
      · subst p
        by_cases wt : w=2
        · subst w; omega
        have q15 : q=15 := by omega
        subst q
        have y0 := a.triple
        have v := a.first
        omega
      omega
    rw [show p=10 by omega] at hl b
    rw [show w=2 by omega] at c
    have q15 : q=15 := by omega
    subst q
    have y0 := a.triple
    have v := a.first
    rw [show p=10 by omega] at v
    omega
  omega

theorem pos_move (a : Live r L x y z R p q w) (m : 28≤p+q+w) :
    0≤cost r p q w ∧ x+L-(R+z)≤14*(p+q+w-27) ∧
    (4*x+2*L)-(4*R+2*z)≤50*(p+q+w-27) := by
  have hr := a.hr
  have hp := a.hp
  have hw := a.hw
  have hl := a.left
  have hd := a.right
  have sm := (minimum_cap a.toStep).2
  obtain ⟨k,_,_,s⟩ := sum_pair a.toStep
  refine ⟨?_,by omega,by omega⟩
  unfold cost
  by_cases u : r=16 ∧ q=26 ∧ p+q+w=28
  · obtain ⟨u,v,j⟩ := u
    subst r q
    have l := a.hL
    have f := a.hR
    rw [show p+w=2 by omega] at s
    omega
  have := Seams.nn (show 0≤r-16 by omega) (show 0≤p+q+w-28 by omega)
  grind

def reserve (r A B : Int) :=
  max (r*max 0 (room2 r A B-30)) (11*r-12*B)

def Safe (r A B H : Int) :=
  0<H → H≤4*(A-B) ∧ (CheapPrefix r A B H ∨ (H≤4*(3*r-1) ∧ highExit r A B))

theorem beginSafe (hr : 16≤r) (hi : r≤27) (ha : 1≤A) (hb : 1≤B)
    (l : lit r A B) :
    Safe r A B (4*(A-B)-reserve r A B) ∧ 4*(A-B)-reserve r A B≤4*(A-B) := by
  have z := Seams.nn (show 0≤r-16 by omega) (show 0≤max 0 (room2 r A B-30) by omega)
  have l1 : 16*(room2 r A B-30)≤reserve r A B ∧ 0≤reserve r A B := by
    have eq : 16*max 0 (room2 r A B-30)≤r*max 0 (room2 r A B-30) := by grind
    unfold reserve; omega
  refine ⟨?_,by omega⟩
  intro t
  refine ⟨by omega,Or.inl ⟨0,by omega,?_,?_,?_⟩⟩
  · unfold lit at l
    rw [Int.mul_zero]
    omega
  · unfold room2 at l1
    omega
  · have l2 : 11*r-12*B≤reserve r A B := by unfold reserve; omega
    unfold room2 at l1
    rw [Int.mul_zero]
    omega

def spend (r p q w : Int) := 4*(3*r-1)*(p+q+w-27)

theorem advance (hi : r≤27) (a : Live r L x y z R p q w)
    (v : Safe r x L H) :
    Safe r R z (H-spend r p q w) ∧ (0<H → H-spend r p q w≤4*(R-z)) := by
  have hr := a.hr
  have hm := a.nonneg
  have no : 0≤spend r p q w := Seams.nn (by omega) (by omega)
  by_cases neg : H≤0
  · unfold Safe; omega
  obtain ⟨d,u⟩ := v (by omega)
  by_cases eq : p+q+w=27
  · have s : spend r p q w=0 := by unfold spend; rw [eq]; grind
    rcases u with u|u
    · obtain ⟨small,high⟩ := heavy hi a eq u (by omega)
      have g : H≤4*(R-z) := by unfold highExit at high; omega
      rw [s,Int.sub_zero]
      exact ⟨fun _ => ⟨g,Or.inr ⟨small,high⟩⟩,fun _ => g⟩
    have := isolated hi a u.2
    omega
  obtain ⟨c,m1,m2⟩ := pos_move a (by omega)
  have hl := a.left
  have hd := a.right
  have g : H-spend r p q w≤4*(R-z) := by unfold spend; unfold cost at c; grind
  refine ⟨fun t => ⟨g,?_⟩,fun _ => g⟩
  rcases u with ⟨n,nn0,hh,hs,hv⟩|u
  · left
    have := Seams.nn (show 0≤r-16 by omega) (show 0≤p+q+w-27 by omega)
    unfold spend
    exact ⟨n+(p+q+w-27),by omega,by grind,by grind,by grind⟩
  have := Seams.nn (show 0≤3*r-1 by omega) (show 0≤p+q+w-28 by omega)
  have := u.1
  unfold spend at t
  grind

-- k is r times the sum of the normalized costs.
inductive Path (r : Int) : Int → Int → Int → Int → Int → Prop where
  | nil (A B : Int) : Path r A B A B 0
  | cons {L x y z R p q w C F k : Int} (a : Live r L x y z R p q w)
      (b : Path r R z C F k) : Path r x L C F (cost r p q w+k)

def spent (A B C F k : Int) := 12*k+4*(A-B)-4*(C-F)

theorem payIdentity (a : Live r L x y z R p q w) (C F k : Int) :
    spent x L C F (cost r p q w+k)=spend r p q w+spent R z C F k := by
  have := a.left
  have := a.right
  unfold spent spend cost
  grind

variable {k : Int}
theorem backward (hi : r≤27) (a : Path r A B C F k)
    (v : Safe r F C H) : Safe r B A (H-spent A B C F k) := by
  induction a with
  | nil => simpa [spent,Int.add_sub_cancel] using v
  | @cons L x y z R p q w C F k s t ih =>
    have e := (advance hi (reverse s) (ih v)).1
    rw [payIdentity s]
    rw [show spend r w q p=spend r p q w by unfold spend; grind] at e
    rw [show H-(spend r p q w+spent R z C F k)=H-spent R z C F k-spend r p q w by omega]
    exact e

theorem sandwich (hi : r≤27) (a : Path r A B C F k) {K : Int}
    (v : Safe r A B H) (w : Safe r F C K)
    (u : H≤4*(A-B)) (l : K≤4*(F-C)) : H+K≤spent A B C F k := by
  induction a generalizing H with
  | nil => unfold spent; omega
  | @cons L x y z R p q w' C F k s t ih =>
    by_cases pos : 0<H
    · obtain ⟨n,g⟩ := advance hi s v
      have z := ih n w (g pos) l
      rw [payIdentity s]
      omega
    have b := backward hi (.cons s t) w
    by_cases big : 0<K-spent x L C F (cost r p q w'+k)
    · have := (b big).1
      omega
    omega

theorem large (hr : 28≤r) (a : Path r A B C F k) :
    fee r C F - fee r A B≤96*k := by
  induction a with
  | nil => omega
  | cons s t ih =>
    have := transfer s.toStep hr s.nonneg
    unfold cost; omega

theorem priceSize (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) :
    fee r A B≤8*reserve r A B ∧ -(8*reserve r B A)≤fee r A B := by
  have t := capacity r A B hr ha hb
  have eq : room2 r B A=room2 r A B := by unfold room2; omega
  have s := Seams.nn (show 0≤r by omega) (show 0≤max 0 (room2 r A B-30) by omega)
  have l : 3*r*max 0 (room2 r A B-30)≤8*(r*max 0 (room2 r A B-30)) := by grind
  unfold reserve
  rw [eq]
  omega

/-- No extra partition hypotheses, for any such path. Exact integer side
    bounds are only used for p+q+w=27 in the interval 16..27. -/
theorem compensation (hr : 16≤r) (a : Path r A B C F k)
    (ha : 1≤A) (hb : 1≤B) (hc : 1≤C) (hf : 1≤F)
    (ls : lit r A B) (lt : lit r C F) :
    0≤reserve r A B+12*k+reserve r F C := by
  by_cases hi : r≤27
  · obtain ⟨u,v⟩ := beginSafe hr hi ha hb ls
    have t : lit r F C := by unfold lit at *; omega
    obtain ⟨w,j⟩ := beginSafe hr hi hf hc t
    have := sandwich hi a u w v j
    unfold spent at this
    omega
  have := large (by omega) a
  have := (priceSize hr ha hb).1
  have := (priceSize hr hc hf).2
  omega
end E612.Mixed

