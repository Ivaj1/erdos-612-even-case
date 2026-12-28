import Lobes
namespace E612.Spine
open Balance Seams Ledger
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {N M x z u v r L y R p q w i j A B a b : Int}

open Mixed
variable {C F H k : Int}

theorem onwards (hi : r≤27) (a : Path r A B C F k)
    (h : Safe r A B H) : Safe r C F (H-spent A B C F k) := by
  induction a generalizing H with
  | nil => simpa [spent] using h
  | @cons L x y z R p q w C F k t s ih =>
    rw [payIdentity t,←Int.sub_sub]
    exact ih (advance hi t h).1

theorem append (s : Path r A B x L k)
    (t : Live r L x y z R p q w) : Path r A B R z (k+cost r p q w) := by
  induction s with
  | nil X Y =>
    have h : Path r X Y R z (cost r p q w+0) := .cons t (.nil _ _)
    simpa using h
  | cons e _ ih =>
    rw [Int.add_assoc]
    exact .cons e (ih t)

theorem reflect (s : Path r A B C F k) : Path r F C B A k := by
  induction s with
  | nil => exact .nil _ _
  | @cons L x y z R p q w C F k t s ih =>
    rw [show cost r p q w+k=k+cost r w q p by unfold cost;grind]
    exact append ih (reverse t)

theorem anchor (hr : 16≤r) (ha : 1≤A) (hb : 1≤B) (hc : 1≤C) (hd : 1≤F)
    (h : lit r A B) (b : band r C F) (s : Path r A B C F k) :
    4*(C-F)≤reserve r A B+12*k := by
  by_cases hi : r≤27
  · have t := onwards hi s (beginSafe hr hi ha hb h).1
    by_cases g : 0<4*(A-B)-reserve r A B-spent A B C F k
    · have q := (t g).2
      unfold band at b
      rcases q with ⟨m,h0,h1,h2,_⟩ | q
      · have := Seams.nn (show 0≤r-16 by omega) (show 0≤m by omega)
        by_cases v : m≤4
        · omega
        have := Seams.nn (show 0≤r-16 by omega) (show 0≤m-5 by omega)
        grind
      unfold highExit at q;omega
    unfold spent at g;omega
  have p := large (by omega) s
  have q := (priceSize hr ha hb).1
  have d : 32*(C-F)≤cap r C F := by
    have t : 7*r+2≤max 0 (margin r C F) := by unfold band Seams.margin at *;omega
    have := Seams.nn (show 0≤r-28 by omega) (show 0≤max 0 (margin r C F) by omega)
    unfold cap band at *
    grind
  unfold fee at p q
  omega

theorem smallF (hn : 15≤N) (hm : 0<M) (ha : 1≤A) (hb : 1≤B)
    (d : A≤B) (b : band (N+1) A B)
    (g : den N A*i=M) (h : den N B*j=M) : f N M A i≤f N M B j := by
  unfold band at b
  have hl := Int.mul_pos (show 0<den N A by unfold den;omega) (show 0<den N B by unfold den;omega)
  have pd : 0≤1900*N^2-den N A*den N B := by
    have := mul (show 0≤70*N-den N A-den N B by unfold den;omega)
      (show 0≤70*N+den N A+den N B by unfold den;omega)
    have := Balance.sq (den N A-den N B)
    have := Balance.sq N
    grind
  have := mul (mul (show 0≤M by omega) (show 0≤B-A by omega)) pd
  have d1 := congrArg (fun t:Int => 475*N^2*den N B*t) g
  have d2 := congrArg (fun t:Int => 475*N^2*den N A*t) h
  apply Int.le_of_mul_le_mul_right _ hl
  unfold f
  rw [show lift N A=0 by unfold lift;omega,show lift N B=0 by unfold lift;omega]
  unfold den at *
  grind (ringSteps := 200000)

theorem magnitude (hn : 15≤N) (hm : 0<M) (ha : 1≤A) (hb : 1≤B)
    (b : band (N+1) A B) (g : den N A*i=M) (h : den N B*j=M) :
    f N M A i-f N M B j ≤ M*(14*N) := by
  have c := ceiling hn hm ha (by unfold band at b;omega) g
  by_cases l : N≤B
  · have d := floor hn hm l (by unfold band at b;omega) h
    have := mul (show 0≤M by omega) (show 0≤6*N-2 by omega)
    grind
  have t := shelf hn hm hb (by omega) h
  have d : 0≤(14*N-(2-18*N)+(3*(B-1)-1))*(15*N+12)-475*N^2 := by
    have := Balance.sq N
    have := mul (show 0≤B-1 by omega) (show 0≤15*N+12 by omega)
    grind
  have := mul (show 0≤M by omega) d
  have := mul (show 0≤15*N+12 by omega) (show 0≤M*(2-18*N)-f N M A i by omega)
  apply Int.le_of_mul_le_mul_right _ (show 0<15*N+12 by omega)
  grind (ringSteps := 250000)
end E612.Spine
