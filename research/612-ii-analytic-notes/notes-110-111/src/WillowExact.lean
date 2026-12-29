import WillowPass
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

theorem boundDue (pos : 0<n) (p : Fit v R L n) (i : Nat) :
    hole v i≤unpaid v R L (i+1) := by
  have d:=p.demand (i+1);have l:=p.reserve (i+1)
  have nr:=p.nr (i+1);have nl:=p.nl (i+3)
  rw [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] at l
  have q:=p.reserve (i+(n*2-1))
  unfold unpaid hole due
  have h : L (i+1)≤cash v i := by
    by_cases x : 0<n
    · rw [show i+(n*2-1)+2=i+1+n*2 by omega,
          show i+(n*2-1)+1=i+n*2 by omega,periodMul p.pl] at q
      have z:=p.nr (i+(n*2-1))
      unfold cash at q;rw [periodMul p.pv] at q;unfold cash;omega
    omega
  omega


def takeL (v : Seq) (n i : Nat) := min (need v i) (cash v (i+n-1))

theorem minimum (pos : 0<n) (p : per n v) (f : frozen v) (k : Int) :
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
    have e:=f i;unfold move transfer at e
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

theorem exactFlow (pos : 0<n) (p : per n v) (k : Int) (f : frozen (rounds v j)) :
    possible v n k ↔ total (hole (rounds v j)) 0 n≤k :=
  (keeps pos p k j).trans (minimum pos (basic p j).1 f k)


end E612.Willow
