import WillowRun
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

theorem minimum' (pos : 0<n) (p : per n v) (f : ∀ i, ¬urgent v i) (k : Int) :
    possible v n k ↔ total (hole v) 0 n≤k := by
  have pu : per n (cash v) := by intro i;unfold cash;rw [p]
  have pl : per n (takeL v n) := by
    intro i;unfold takeL
    rw [show i+n+n-1=i+n-1+n by omega,pu];unfold need;rw [p]
  have eq (i : Nat) : takeL v n (i+1)=min (need v (i+1)) (cash v i):=by
    unfold takeL;rw [show i+1+n-1=i+n by omega,pu]
  constructor
  · rintro ⟨R,L,h,z⟩
    have q (i j : Nat) : total (hole v) i j ≤ total (unpaid v R L) (i+1) j := by
      induction j generalizing i with
      | zero => exact Int.le_refl _
      | succ j ih =>
        rw [total,total]
        exact Int.add_le_add (boundDue pos h i) (ih _)
    have a:=q 0 n
    have b : per n (unpaid v R L) := by intro i;unfold unpaid need;rw [p,h.pr,h.pl]
    rw [around b] at a;omega
  intro b
  refine ⟨fun _=>0,takeL v n,⟨p,fun _=>rfl,pl,fun _=>Int.le_refl _,?_,?_,?_⟩,?_⟩
  · intro i;unfold takeL need cash;omega
  · intro i;unfold takeL;omega
  · intro i;rw [show i+2=i+1+1 by omega,eq];omega
  have ploc (i : Nat) :
      unpaid v (fun _=>0) (takeL v n) (i+1)=hole v i := by
    have e:=f i;unfold urgent bill at e
    unfold unpaid hole due;rw [eq]
    dsimp only;unfold need cash at *;omega
  have q (i j : Nat) : total (unpaid v (fun _=>0) (takeL v n)) (i+1) j=total (hole v) i j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [total,total,ploc,ih]
  have a:=q 0 n
  have c : per n (unpaid v (fun _=>0) (takeL v n)) := by
    intro i;unfold unpaid need;rw [p,pl]
  rw [around c] at a;omega


theorem depth (pos : 0<n) (p : per n v) (s : ∀ i,¬trail v i (j+1)) (k : Int) :
    possible v n k ↔ total (hole (rounds v j)) 0 n≤k :=
  (keeps pos p k j).trans (minimum' pos (basic p j).1 (fun i e=>s _ (trace p e)) k)

def remnant (v : Seq) (i : Nat) := max 0 (-bill v i)

theorem endCost (p : per n v) (s : ∀ i, ¬urgent v i) :
    total v 0 n=total (hole v) 0 n-total (remnant v) 0 n := by
  have eq (i : Nat) : v (i+1)=hole v i-remnant v i+cash v i-cash v (i+1) := by
    have e:=s i
    unfold urgent at e;unfold remnant hole due
    unfold bill need cash at *;omega
  have h (i j : Nat) :
      total v (i+1) j=total (hole v) i j-total (remnant v) i j+cash v i-cash v (i+j) := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      rw [total,total,total,eq,ih,show i+1+j=i+(j+1) by omega];omega
  have y:=h 0 n
  rw [around p] at y
  unfold cash at y;rw [p] at y;omega

theorem finalCost {P : Price} (pa : per n a)
    (s : ∀ i, ¬trail (cost r t a P) i (j+1)) :
    r*t*n-total a 0 n=total (hole (rounds (cost r t a P) j)) 0 n-
      total (remnant (rounds (cost r t a P) j)) 0 n := by
  have p : per n (cost r t a P) := by
    intro i;unfold cost
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,pa,pa,pa]
  have m:=basic p j
  rw [←balance (P:=P) pa,←m.2.1]
  exact endCost m.1 (fun i e=>s _ (trace p e))


end E612.Willow
