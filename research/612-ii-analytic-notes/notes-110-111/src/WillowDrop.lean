import WillowFlow
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

def unpaid (v R L : Seq) (i : Nat) := need v i-R i-L i
def right (R T : Seq) (i : Nat) := max 0 (R (i+3)-T (i+2))
def left (v R L T : Seq) (i : Nat) :=
  min (L (i+3)) (min (need v (i+3)-max (R (i+3)) (T (i+2)))
    (cash v (i+2)-max (R (i+1)) (T i)))
def loss (v R L T : Seq) (i : Nat) := hit (cash v (i+2)) (R (i+1)) (T i) (L (i+3))

theorem spares (p : Fit v R L n) (h : shield v T n) (i : Nat) :
    max (R (i+1)) (T i)≤need v (i+1) ∧ max (R (i+1)) (T i)≤cash v (i+2) := by
  have a:=p.demand (i+1);have b:=p.reserve (i+1)
  have c:=p.nl (i+1);have d:=p.nl (i+3);have m:=h.2 i
  simp only [Nat.add_assoc,Nat.reduceAdd] at b
  unfold safe at m;omega

theorem fitAfter (p : Fit v R L n) (h : shield v T n) :
    Fit (rem v T) (right R T) (left v R L T) n := by
  refine ⟨leftOver p.pv h,?_,?_,?_,?_,?_,?_⟩
  · intro i;unfold right
    rw [show i+n+3=i+3+n by omega,show i+n+2=i+2+n by omega,p.pr,h.1]
  · intro i;unfold left cash need
    rw [show i+n+3=i+3+n by omega,show i+n+2=i+2+n by omega,
      show i+n+1=i+1+n by omega,p.pl,p.pr,p.pr,p.pv,p.pv,h.1,h.1]
  · intro i;unfold right;omega
  · intro i
    have :=(spares p h i).2
    have u:=(spares p h (i+2)).1
    rw [show i+2+1=i+3 by omega] at u
    have :=p.nl (i+3)
    unfold left;omega
  · intro i;rw [(parts h i).1];unfold right left;omega
  intro i;rw [(parts h (i+1)).2.1];unfold right left
  simp only [Nat.add_assoc,Nat.reduceAdd];omega

theorem drop (p : Fit v R L n) (h : shield v T n) (i : Nat) :
    unpaid (rem v T) (right R T) (left v R L T) i≤
    unpaid v R L (i+3)+loss v R L T i-loss v R L T (i+2) := by
  have a:=p.reserve (i+1);have b:=p.demand (i+5)
  have c:=p.reserve (i+3);have m:=h.2 (i+2)
  have :=p.nr (i+1);have :=p.nr (i+5)
  simp only [Nat.add_assoc,Nat.reduceAdd] at a c m
  have z:=pressure (L:=L (i+3)) (J:=L (i+5)) m (by omega) (by omega)
    (by have :=p.demand (i+3);omega) (by omega) (p.nr (i+3))
  unfold unpaid;rw [(parts h i).1]
  unfold left right loss;simp only [Nat.add_assoc,Nat.reduceAdd]
  unfold hit at *
  omega

theorem improves (p : Fit v R L n) (h : shield v T n) :
    total (unpaid (rem v T) (right R T) (left v R L T)) 0 n≤total (unpaid v R L) 0 n := by
  have pl : per n (loss v R L T) := by
    intro i;unfold loss cash
    rw [show i+n+3=i+3+n by omega,show i+n+2=i+2+n by omega,
        show i+n+1=i+1+n by omega,p.pv,p.pr,p.pl,h.1]
  have pu : per n (unpaid v R L):=by intro i;unfold unpaid need;rw [p.pv,p.pr,p.pl]
  have s:=addBound (x:=unpaid (rem v T) (right R T) (left v R L T))
    (y:=fun i=>unpaid v R L (i+3)) (z:=loss v R L T) (k:=1)
    (fun i=>by rw [Int.one_mul];exact drop p h i) 0 n
  have a (i j : Nat) : total (fun k=>unpaid v R L (k+3)) i j=total (unpaid v R L) (i+3) j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih => rw [total,total,ih,show i+1+3=i+3+1 by omega]
  rw [a,around pu,around pl (0+2),Int.one_mul] at s;omega


end E612.Willow
