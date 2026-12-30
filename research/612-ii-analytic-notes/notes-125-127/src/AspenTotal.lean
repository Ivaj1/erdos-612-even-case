import AspenTrade
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


open Harbor
noncomputable def value (r A B : Int) : Rat := -(price r A B : Rat)/14850000000

theorem padding (hr : 200≤r) (A : Int) (b : 1≤B) :
    price r A B≤1485000000*(r-1)*max 0 (12*r-14-A-B) := by
  have v:=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤max 0 (12*r-14-A-B) by omega)
  by_cases k : B≤A
  · have g : shell r A B≤36*max 0 (12*r-14-A-B) := by unfold shell;omega
    have y:=Int.mul_le_mul_of_nonneg_left g (show 0≤r-4 by omega)
    have z : 37500000*roof r A B≤1485000000*(r-1)*max 0 (12*r-14-A-B) := by
      unfold roof;grind
    rw [plus k];unfold limb;omega
  have a:=nonneg hr (show A≤B by omega)
  rw [flip hr,plus (show A≤B by omega)];grind

theorem rational (hr : 200≤r) (A : Int) (b : 1≤B) :
    -Harbor.reserve 8 r A B≤value r A B := by
  have k:=Rat.intCast_le_intCast.mpr (padding hr A b)
  have l : ((max 0 (12*r-14-A-B) : Int) : Rat)≤max 0 (margin 8 r A B) := by
    unfold margin cut
    simp only [show (8:Int)≠7 by decide, ↓reduceIte]
    have p : 0≤max 0 ((B:Rat)/r-2) := by grind
    by_cases a : (0:Int)≤12*r-14-A-B
    · rw [show max 0 (12*r-14-A-B)=12*r-14-A-B by omega];grind
    rw [show max 0 (12*r-14-A-B)=0 by omega];grind
  have e:=Rat.mul_le_mul_of_nonneg_left l
    (show 0≤(r:Rat)-1 by have :=Rat.intCast_le_intCast.mpr hr;grind)
  unfold value Harbor.reserve;grind

theorem safe (hr : 200≤r) : limit 8 r (value r) := by
  intro A B a b lit
  refine ⟨rational hr A b,?_⟩
  have f:=rational hr B a
  unfold value at *
  rw [flip hr A B];grind

theorem raw {a u : Harbor.Seq} (hr : 200≤r) (s : Harbor.Word 8 r a u) (i : Nat)
    (h : mark 8 r a i) (j : mark 8 r a (i+3)) :
    Gate r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have f:=s.triple i;have g:=s.triple (i+1);have k:=s.triple (i+2)
  have b:=Harbor.pair s i;have c:=Harbor.pair s (i+1)
  unfold mark lit at h j
  simp only [Nat.add_assoc,Nat.reduceAdd] at f g k j c
  exact ⟨hr,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),by omega,by omega,
    by omega,b,by grind,by omega,by omega⟩


theorem covered {a u : Harbor.Seq} (hr : 200≤r) (sc : Scalar r) (s : Harbor.Word 8 r a u) :
    Covered 8 r a u (value r) := by
  refine ⟨safe hr,?_⟩
  intro i h j
  have st:=raw (by omega) s i h j
  have h0:=Rat.intCast_le_intCast.mpr (transfer hr sc st)
  unfold value Harbor.cost at *;grind +verbose

open HalfCore
open Harbor
variable {aa uu : HalfCore.Seq} {n : Nat}

theorem mean (hr : 200≤r) (sc : Scalar r) (s : Harbor.Word 8 r aa uu) (pa : per n aa) (pu : per n uu)
     : 8*r*n≤total aa 0 n := by
  have h:=Harbor.from_price (n:=n) s (covered hr sc s) pa pu
  have integral (j m : Nat) : Cycle.sum m (fun i=>Harbor.widths aa (j+i))=(total aa j m:Rat) := by
    induction m with
    | zero => simp [Cycle.sum,total]
    | succ m ih =>
      rw [Cycle.succ,ih,join aa j m 1]
      simp only [total,Harbor.widths];grind
  have k:=integral 0 n
  simp only [Nat.zero_add] at k
  rw [k] at h
  exact Rat.intCast_le_intCast.mp (by grind)

theorem fromScalar (hr : 200≤r) (sc : Scalar r) (pos : 0<n) (pa : per n aa) (pu : per n uu)
    (ha : ∀ i, 1≤aa i) (hu : ∀ i, 0<uu i)
    (tr : ∀ i, aa i+aa (i+1)+aa (i+2)=8*(3*r-1)+uu (i+1))
    (cc : Checks r aa uu)  : 8*r*n≤total aa 0 n := by
  have s:=fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 8 r aa uu :=
    ⟨Or.inr (Or.inl rfl),by omega,ha,fun _=>hu _,fun i=>by have :=tr i;omega,s.pair⟩
  exact mean hr sc a0 pa pu



end E612.Aspen
