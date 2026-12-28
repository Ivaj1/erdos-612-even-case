import Telescope
/-! The exterior score, for every residue of the length. -/
namespace E612.Balance
open HalfCore Excursion
open Ledger (Word)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {M r : Int} {a u g : HalfCore.Seq} {j n k l : Nat}

def gamma (r : Int) (a : HalfCore.Seq) (j n : Nat) :=
  13*E r a j n + 5*(a j+a (j+n+1))-4*(a (j+1)+a (j+n))-18*r+40

def score (r : Int) (a : HalfCore.Seq) (j n : Nat) :=
  48*gamma r a j n+cash (r-1) (a (j+1)) (a j)+cash (r-1) (a (j+n)) (a (j+n+1))

def fee (u : HalfCore.Seq) (j : Nat) :=
  4*(u (j+1)+u (j+2)-28)+5*(u (j+3)-1)

def fees (u : HalfCore.Seq) (j : Nat) : Nat → Int
  | 0 => 0
  | k+1 => fees u j k + fee u (j+3*k)

theorem zeroGamma (r : Int) (a : HalfCore.Seq) (j : Nat) :
    gamma r a j 0=a j+a (j+1)-18*r+40 := by
  simp [gamma,E,total]; omega

theorem oneGamma (s : Word r a u) (j : Nat) :
    gamma r a j 1=5*(u (j+1)-1) := by
  have := s.triple j
  simp [gamma,E,total,Nat.add_assoc]
  omega

theorem twoGamma (s : Word r a u) (j : Nat) :
    gamma r a j 2=18*r-50-a (j+1)-a (j+2)+5*(u (j+1)+u (j+2)) := by
  have h := s.triple j
  have k := s.triple (j+1)
  simp only [gamma,E,total,Nat.add_assoc,Nat.reduceAdd] at k ⊢
  omega

theorem gammaChange (s : Word r a u) (j n : Nat) :
    gamma r a j (n+3)=gamma r a j n+fee u (j+n) := by
  have h := s.triple (j+n)
  have q := s.triple (j+n+1)
  have w := s.triple (j+n+2)
  unfold gamma E fee
  rw [join,show j+1+n=j+n+1 by omega,show ((n+3:Nat):Int)=(n:Int)+3 by omega]
  simp only [total,Nat.add_assoc,Nat.reduceAdd] at h q w ⊢
  grind

theorem gammaAll (s : Word r a u) (j l k : Nat) :
    gamma r a j (l+3*k)=gamma r a j l+fees u (j+l) k := by
  induction k with
  | zero => simp [fees]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,gammaChange s,ih,fees,
      show j+(l+3*k)=j+l+3*k by omega]
    omega

theorem payBridge (s : Word r a u) (d : UnitPrice r M a g)
    (left : ready r a j) (right : ready r a (j+n)) :
    M*score r a j n≤13*net r M a g j n := by
  have hr := s.hr
  have f := margin (by omega) d.pos (s.ha _) (s.ha _) left.1 left.2 (d.eq _) (d.eq _)
  have h := margin (by omega) d.pos (s.ha _) (s.ha _) right.2 right.1 (d.eq _) (d.eq _)
  unfold score gamma net tag pi
  unfold theta at *
  grind

theorem discount (s : Word r a u)
    (left : ready r a j) (right : ready r a (j+n)) :
    48*gamma r a j n+6*(5*r-64) ≤ score r a j n := by
  have := s.ha (j+1); have := s.ha (j+n)
  unfold ready endSmall at left right
  unfold score cash
  omega

theorem stationary (s : Word r a u)
    (left : ready r a j) (right : ready r a (j+(1+3*k)))
    (good : 0≤fees u (j+1) k) :
    6*(5*r-64) ≤ score r a j (1+3*k) := by
  have e := discount s left right
  rw [gammaAll s,oneGamma s] at e
  have := s.hu j
  omega

theorem feesNonneg (s : Word r a u)
    (e : ∀ t, t<k → 28≤u (j+3*t+1)+u (j+3*t+2)) :
    0≤fees u j k := by
  induction k with
  | zero => simp [fees]
  | succ k ih =>
    have := ih (fun t h => e t (by omega))
    have := e k (by omega)
    have w := s.hu (j+3*k+2)
    rw [show j+3*k+2+1=j+3*k+3 by omega] at w
    rw [fees]
    unfold fee
    omega
end E612.Balance
