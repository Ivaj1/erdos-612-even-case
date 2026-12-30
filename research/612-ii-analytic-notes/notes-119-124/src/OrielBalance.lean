import OrielAudit
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

open Harbor
open E612.Cycle
open scoped Classical
variable {T : Int} {a u : Harbor.Seq} {n : Nat} {saving : Nat → Rat}

theorem universal {φ : Price} (s : Word T r a u) (h : Valid T r a u φ saving)
    (d : Period n a) (c : Period n u) :
    sum n (bonus T r a u φ saving)≤(3*(r:Rat)-1)*(sum n (widths a)-(n:Rat)*T*r) := by
  have v:=globalSum s h d c
  rw [halves s d c,Harbor.identity s d] at v
  obtain ⟨p,j,b⟩:=scaling s.hr
  have e : 0<rate r := by
    have :=Rat.mul_pos (show 0<1+eps r by grind) p
    unfold rate;grind
  have k : rate r*(3*(r:Rat)-1)=2*(1+eps r)*(3-eps r) := by
    unfold rate
    have :=congrArg (· * eps r) j
    grind
  apply Rat.le_of_mul_le_mul_left _ e
  rw [←Rat.mul_assoc,k];exact v

def validEnds (r : Int) (a : Harbor.Seq) (i : Nat) :=
  r-5≤a i ∧ r-5≤a (i+1) ∧ r-5≤a (i+3) ∧ r-5≤a (i+4)

def remainder (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  (cost 9 r (u (i+1)) (u (i+2)) (u (i+3)):Rat)-value r (a (i+1)) (a i)+value r (a (i+4)) (a (i+3))

theorem wideGain (hr : 320≤r) (s : Harbor.Word 9 r a u) (i : Nat) (h : mark 9 r a i)
    (j : mark 9 r a (i+3)) (g0 : validEnds r a i) : 0≤remainder r a u i := by
  obtain ⟨a1,a2,a3,a4⟩:=g0
  have f:=s.triple i;have g:=s.triple (i+1);have k:=s.triple (i+2)
  have b:=Harbor.pair s i;have c:=Harbor.pair s (i+1)
  unfold mark lit at h j
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g k j c
  have st : Step r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) :=
    ⟨hr,a1,a2,a3,a4,s.hu i,s.hu (i+1),s.hu (i+2),by omega,by omega,by omega,b,by grind,by omega,by omega⟩
  have h0:=Rat.intCast_le_intCast.mpr (transfer st)
  unfold remainder value Harbor.cost;grind

noncomputable def retained (r : Int) (a u : Harbor.Seq) (use : Nat → Prop) (i : Nat) :=
  if validEnds r a i ∧ ¬use i then (0:Rat) else remainder r a u i

noncomputable def accountSum (r : Int) (a u : Harbor.Seq) (n : Nat) (use : Nat → Prop) :=
  sum n (bonus 9 r a u (value r) (retained r a u use))

theorem audited (hr : 320≤r) (s : Harbor.Word 9 r a u) (use : Nat → Prop) :
    Valid 9 r a u (value r) (retained r a u use) := by
  intro i h j
  unfold retained
  split
  next e =>
    have :=wideGain hr s i h j e.1
    unfold remainder at *;grind
  unfold remainder;grind

theorem balance (hr : 320≤r) (g : Ivy.Input r 9 n a u) (use : Nat → Prop) :
    accountSum r a u n use≤(3*(r:Rat)-1)*((HalfCore.total a 0 n:Rat)-9*r*n) := by
  have s:=HalfCore.fromChecks (r:=r) (by omega) g.len g.width g.delta g.pos g.rule g.contacts
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,fun i=>(g.size i).1,fun _=>g.pos _,fun i=>by have :=g.rule i;omega,s.pair⟩
  have h:=universal (n:=n) a0 (audited hr a0 use) g.width g.delta
  have integral (j m : Nat) : Cycle.sum m (fun i=>Harbor.widths a (j+i))=(HalfCore.total a j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,HalfCore.total]
    | succ m ih =>
      rw [Cycle.succ,ih,HalfCore.join a j m 1]
      simp only [HalfCore.total,Harbor.widths];grind
  have k:=integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  unfold accountSum;grind

theorem nonnegative (hr : 320≤r) (g : Ivy.Input r 9 n a u) (use : Nat → Prop)
    (v : 0≤accountSum r a u n use) : 9*r*n≤HalfCore.total a 0 n := by
  have w:=balance hr g use
  have p : 0<3*(r:Rat)-1 := by have :=Rat.intCast_le_intCast.mpr hr;grind
  have :=Rat.le_of_mul_le_mul_left (a:=0) (b:=(HalfCore.total a 0 n:Rat)-9*r*n) (by grind) p
  exact Rat.intCast_le_intCast.mp (by grind)
end E612.Oriel
