import Twins
import RoundGap
namespace E612.Spacing.SmallPair
open E612.Spine.Examples E612.Spacing.Twins E612.Charges
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sub : List Label := List.replicate 4 (14,13,1) ++
  [(15,13,1),(13,14,1),(12,14,1),(10,15,2),(8,16,2),(7,16,3),(7,15,4),(6,15,5),
   (5,15,6),(4,15,7),(3,15,8),(2,16,8),(2,15,10),(1,14,12),(1,13,15)] ++
   List.replicate 4 (1,13,14) ++ [(1,14,13)]

def visit : List Int → Nat → Int → Int → Int → Int → Int → Bool
  | [],_,L,x,b,C,V => decide (L=16 ∧ x=205 ∧ b=4 ∧ C=0 ∧ V=0)
  | p::t,n,L,x,b,C,V =>
    let y := 423+p-x-L
    decide (0<L ∧ 0<x ∧ 0<b ∧ 0<p ∧ p*L+b*x≤32*p*b) &&
    (m16 x L == (decide (3≤n ∧ n≤75 ∧ n%3=0))) &&
    visit t (n+1) x y p (C-(if 3≤n ∧ n<75 then p-9 else 0)) (V-(p-9))

theorem observed :
    sub.length=24 ∧ visit ([15,12,1]++unpack sub++[1,12,15,4]) 0 16 205 4 6 3=true ∧
    121+306>32*14+(12-14)*(11:Int) := by decide +kernel

theorem actual :
    single 16 205 217 13 15 12 1 / rate 16=(1179:Rat)/17 ∧
    single 16 206 216 13 15 12 1 / rate 16=(1192:Rat)/17 ∧
    4*(47*(6:Int)-363)= -324 ∧ ((1179:Rat)+1192)/17 < 324 :=
  by decide +kernel

theorem repair {a u : Ledger.Seq} {i m : Nat} (s : Ledger.Word 16 a u)
    (h : Hole 16 a i m) (b : twist a i (m+4)=363) :
    -6≤rent u i (m+4) := by
  apply rounded s h
  · rw [b];decide
  rw [b]
  have t (x y : Int) : 0≤Mixed.reserve 16 x y := by unfold Mixed.reserve; omega
  have := t (a i) (a (i+1));have := t (a (i+(m+4)+1)) (a (i+(m+4)))
  unfold room;omega
end E612.Spacing.SmallPair
