import WillowExact
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

def cost (r t : Int) (a : Seq) (P : Price) (i : Nat) :=
  P (a i) (a (i+1))-P (a (i+1)) (a (i+2))+r*t-a (i+1)

structure Regular (r t d : Int) (P : Price) : Prop where
  low : ∀ x y z p, 1≤x → x≤2*d → 1≤y → y≤2*d → 1≤z → z≤2*d →
    x+y+z=d+p → 1≤p → y≤r*p → P x y-P y z+r*t-y≤0
  slope : ∀ x y z, 1≤x → x≤2*d → 1≤y → y≤z → z≤2*d → P x z-P x y≤z-y

variable {P : Price} {x₀ y₀ z₀ p m H : Int}

theorem bound (b : Regular r t d P) (hr : 2≤r) (hd : d=t*(3*r-1))
    (u : 3*t≤2*H) (v : H≤r+t+1) (h : 0≤H)
    (ax : 1≤x₀) (bx : x₀≤2*d) (ay : 1≤y₀) (byy : y₀≤2*d)
    (az : 1≤z₀) (bz : z₀≤2*d) (ap : 1≤p)
    (e : x₀+y₀+z₀=d+p) (e' : y₀≤2*r*p) :
    P x₀ y₀-P y₀ z₀+r*t-y₀≤H := by
  let c:=min p H
  have ac:0≤c:=by unfold c;omega
  have eq : y₀≤r*(p+c) := by
    by_cases m : p≤H
    · rw [show c=p by unfold c;omega];grind
    rw [show c=H by unfold c;omega]
    have :=Int.mul_le_mul_of_nonneg_left u (show 0≤r by omega)
    have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤p-H-1 by omega)
    grind
  by_cases g : y₀≤r*p
  · have :=b.low _ _ _ _ ax bx ay byy az bz e ap g;omega
  have :=Int.mul_le_mul_of_nonneg_right hr (show 0≤p by omega)
  have bd : z₀+c≤2*d:=by unfold c;omega
  have s:=b.low x₀ y₀ (z₀+c) (p+c) ax bx ay byy (by omega) bd (by omega) (by omega) eq
  have :=b.slope _ _ _ ay byy az (by omega) bd
  unfold c at *;omega

theorem record (b : Regular r t d P) (c : Briar.Field r d M n a u w)
    (hi : ∀ i, a i≤2*d) (hd : d=t*(3*r-1))
    (z : 3*t≤2*H) (p : H≤r+t+1) (h : 0≤H) :
    per n (cost r t a P) ∧
    (∀ i,0<cost r t a P i → r*u (i+1)<a (i+1)) ∧
    (∀ i,need (cost r t a P) i≤H) := by
  refine ⟨?_,?_,?_⟩
  · intro i;unfold cost
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,c.pa,c.pa,c.pa]
  · intro i g
    by_cases m : a (i+1)≤r*u (i+1)
    · have :=b.low _ _ _ _ (c.wide _) (hi _) (c.wide _) (hi _) (c.wide _) (hi _)
        (c.triple i) (c.hu _) m
      unfold cost at g;omega
    omega
  intro i
  obtain ⟨m,_,size,lim,_⟩:=c.ct i
  have sz:=Int.le_trans size (Int.mul_le_mul_of_nonneg_right lim (Int.le_of_lt (c.hu (i+1))))
  have :=bound b c.hr hd z p h (c.wide _) (hi _) (c.wide _) (hi _) (c.wide _) (hi _)
    (c.hu _) (c.triple i) sz
  unfold need cost;omega

theorem balance (pa : per n a) (P : Price) :
    total (cost r t a P) 0 n=r*t*n-total a 0 n := by
  have z (i j : Nat) : total (cost r t a P) i j=r*t*j-total a (i+1) j+
    P (a i) (a (i+1))-P (a (i+j)) (a (i+j+1)) := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      rw [total,total,ih,Int.natCast_succ,Int.mul_add,Int.mul_one,show i+1+j=i+(j+1) by omega]
      unfold cost;rw [show i+2=i+1+1 by omega];omega
  rw [z,around pa,show 0+n+1=0+1+n by omega,pa 0,pa (0+1)];omega

theorem height (b : Regular r t d P) (c : Briar.Field r d M n a u w)
    (hi : ∀ i, a i≤2*d) (hd : d=t*(3*r-1))
    (z : 3*t≤2*H) (p : H≤r+t+1) (h : 0≤H) :
    ∃ j : Nat, (j:Int)≤n*H ∧ frozen (rounds (cost r t a P) j) ∧
      ∀ k, possible (cost r t a P) n k ↔
        total (hole (rounds (cost r t a P) j)) 0 n≤k := by
  obtain ⟨pv,_,bb⟩:=record b c hi hd z p h
  obtain ⟨j,e,f⟩:=fromHeight c.pos pv bb
  exact ⟨j,e,f,fun k=>exactFlow c.pos pv k f⟩


end E612.Willow
