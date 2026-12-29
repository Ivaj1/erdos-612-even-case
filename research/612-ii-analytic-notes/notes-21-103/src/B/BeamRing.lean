import BeamFrame
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {v C : Int}

open E612.Cycle
variable {a u : Harbor.Seq} {n i : Nat} {g : Nat → Rat}

open Link
def fundIn (r : Int) (a : Harbor.Seq) (i : Nat) := reserve r (a (i+1)) (a i)
def fundOut (r : Int) (a : Harbor.Seq) (i : Nat) := reserve r (a i) (a (i+1))
def OpenTest (r : Int) (a u : Harbor.Seq) (n : Nat) := ∀ i k, k<n →
  ¬chooseMark r a i → chooseMark r a (i+3) →
  segment (chooseMark r a) (i+3) k → ¬chooseMark r a (i+6+3*k) →
  charge (fee r u) (i+3) k<0 →
  (k:Int)*31*(3*r-1)<(15*r+4)*(delta a (i+3)-delta a (i+3+3*k)) →
  0<delta a (i+3)-delta a (i+3+3*k) →
  (k:Int)*31*(3*r-1)<(15*r+4)*(27*r-12) →
  0≤fundIn r a (i+3)+charge (fee r u) (i+3) k+fundOut r a (i+3+3*k)


theorem assemble (s : Word 9 r a u) (h : Feasible (chooseMark r a) (fee r u)
    (fundOut r a) (fundIn r a) g) : Flex (α r a u) (β r a u) 9 r a u (chooseMark r a) g := by
  intro j
  refine ⟨fun l f => (h j).1 ⟨l,f⟩,?_,?_⟩
  · intro l f
    have b := payIn (obtainOut s l f)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ((h j).2.1 l f) (scaling s.hr).2.2) b
  intro l f
  have b := payIn (obtainIn s l f)
  apply Rat.le_trans _ b
  have := Rat.mul_le_mul_of_nonneg_left ((h j).2.2 l f) (scaling s.hr).2.2
  unfold fundIn at this
  simp only [Nat.add_assoc,Nat.reduceAdd] at this
  grind

theorem mean (s : Word 9 r a u) (d : Period n a) (c : Period n u) (pos : 0<n)
    (v : OpenTest r a u n) : (n:Rat)*9*r≤sum n (widths a) := by
  obtain ⟨w,bc,m⟩:=choice s d
  have t (i j : Nat) : u (i+n+j)=u (i+j) := by rw [show i+n+j=i+j+n by omega,c]
  have l (i j : Nat) : a (i+n+j)=a (i+j) := by rw [show i+n+j=i+j+n by omega,d]
  have ap : Period n (α r a u) := by intro i;unfold α;rw [l,l,l,l,t,t,t]
  have bp : Period n (β r a u) := by intro i;unfold β;rw [l,l,l,d,t,t,t]
  have f : Period n (fee r u) := by intro i;unfold fee;rw [t,t,t]
  have x : Period n (fundOut r a) := by intro i;unfold fundOut;rw [l,d]
  have h : Bal n (chooseMark r a) (fee r u) (fundOut r a) (fundIn r a) := by
    refine ⟨loopPaid s d,?_⟩
    intro i k lo j r0 u1 t
    by_cases b : charge (fee r u) (i+3) k<0
    · obtain ⟨t0,x,y⟩:=span s r0 u1 b
      exact v i k lo j r0 u1 t b t0 x y
    have x : 0≤fundIn r a (i+3) := (money s.hr _ _).2.2
    have y : 0≤fundOut r a (i+3+3*k) := (money s.hr _ _).2.2
    grind
  obtain ⟨g,gp,hg⟩:=(iffPrice m f x pos).1 h
  exact meanFlex (combine s d) ap bp s w bc m gp (assemble s hg) d c

open HalfCore



theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (v : OpenTest r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  have h := mean (n:=n) a0 pa pu pos v
  have integral (j m : Nat) : Cycle.sum m (fun i => Harbor.widths a (j+i))=(HalfCore.total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,HalfCore.total]
    | succ m ih =>
      rw [Cycle.succ,ih,join a j m 1]
      simp only [HalfCore.total,Harbor.widths];grind
  have k := integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

end E612.Beam
