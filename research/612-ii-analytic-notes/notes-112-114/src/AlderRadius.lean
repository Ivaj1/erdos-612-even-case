import AlderBudget
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def stop (r t : Int) (w : Nat → Pt) (i m : Nat) : Prop :=
  ∃ j, i≤j ∧ j<i+m ∧ seam r t (widthAt w) (exc w) j

def cut (v : Seq) (i l n m : Nat) : Prop :=
  total (plus v) (i+l) n≤total (minus v) i (l+n+m)

theorem cover (h : Data r t w) (ok : ¬Counter r t)
    (x : stop r t w (i+2) l ∨ 6000*(r*r)≤total (norm (raw r w)) (i+2) l)
    (y : stop r t w (i+2+l+n) m ∨ 6000*(r*r)≤total (norm (raw r w)) (i+2+l+n) m) :
    cut (raw r w) (i+2) l n m := by
  let v:=raw r w
  have a0 : ∀ j,0≤plus v j:=fun _=>Int.le_max_left _ _
  have a1 : ∀ j,0≤minus v j:=fun _=>Int.le_max_left _ _
  have pay (c : total v (i+2+l) n ≤ total (minus v) (i+2) l + total (minus v) (i+2+l+n) m) :
      cut v (i+2) l n m := by
    have :=ledger v (i+2+l) n
    unfold cut
    rw [join,join,show i+2+(l+n)=i+2+l+n by omega]
    omega
  have b : total v (i+2+l) n≤2000*(r*r) := by
    rw [show i+2+l=i+l+2 by omega];exact cap h ok _ _
  rcases x with ⟨a,s,d,f⟩|g
  · rcases y with ⟨c,e,j,u⟩|g
    · have y0 : a+(c-a)=c:=by omega
      have t0:=between h ok (m:=c-a) f (by rwa [y0])
      have c1:=sub _ a0 (show a+1≤i+2+l by omega) (show i+2+l+n≤a+1+(c-a) by omega)
      have c2:=sub _ a1 (show i+2≤a+1 by omega) (show a+1+(c-a)≤i+2+(l+n+m) by omega)
      have c3:=ledger v (a+1) (c-a)
      change total v _ _≤0 at t0
      change cut v _ _ _ _
      unfold cut;omega
    apply pay
    have c : total v (i+2+l+n) m≤2000*(r*r):=by
      rw [show i+2+l+n=i+l+n+2 by omega];exact cap h ok _ _
    change 6000*(r*r)≤total (norm v) _ _ at g
    have :=ledger v (i+2+l+n) m;have :=nn _ a1 (i+2) l
    omega
  apply pay
  have c : total v (i+2) l≤2000*(r*r):=cap h ok _ _
  change 6000*(r*r)≤total (norm v) _ _ at g
  have :=ledger v (i+2) l;have :=nn _ a1 (i+2+l+n) m;omega

theorem long (h : Data r t w) (lo : 1≤k) (hi : k=1 ∨ 256*(k:Int)≤r)
    (i m : Nat) (a : ¬stop r t w i (m*(9*k))) :
    (m:Int)*((k:Int)*k)≤256*total (norm (raw r w)) i (m*(9*k)) := by
  induction m generalizing i with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.succ_mul] at a ⊢
    have g : ¬stop r t w i (m*(9*k)) := by
      rintro ⟨x,e,f,j⟩;exact a ⟨x,e,by omega,j⟩
    have z:=ih i g
    rw [join,Int.natCast_succ,Int.add_mul,Int.one_mul]
    by_cases p : 256*total (norm (raw r w)) (i+m*(9*k)) (9*k)<(k:Int)*k
    · obtain ⟨x,e,f,j⟩:=quiet (grid h) hi lo p
      exact False.elim (a ⟨x,by omega,by omega,j⟩)
    omega

def scale (r : Int) := (r.toNat+511)/512
def radius (r : Int) := 402653184000*(9*scale r)

theorem thick (h : Data r t w) (i : Nat) :
    stop r t w i (radius r) ∨ 6000*(r*r)≤total (norm (raw r w)) i (radius r) := by
  have hr:=h.range.hr
  have lo : 1≤scale r:=by unfold scale;omega
  have hi : scale r=1 ∨ 256*(scale r:Int)≤r:=by unfold scale;omega
  have d : r≤512*(scale r:Int):=by unfold scale;omega
  by_cases c : stop r t w i (radius r)
  · exact .inl c
  right
  have x:=long h lo hi i 402653184000 c
  have e:=Int.mul_le_mul_of_nonneg_left d (show 0≤r by omega)
  have f:=Int.mul_le_mul_of_nonneg_right d (show 0≤512*(scale r:Int) by omega)
  have p : r*r≤262144*((scale r:Int)*scale r) := by grind
  unfold radius;omega

theorem radiusBound (h : Data r t w) (ok : ¬Counter r t) (i n : Nat) :
    cut (raw r w) (i+2) (radius r) n (radius r) :=
  cover h ok (thick h _) (thick h _)
end E612.Alder
