import IvyCycle
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {a u : HalfCore.Seq}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def narrow (a : HalfCore.Seq) (D0 : Int) :=
  ∀ i, a i≤D0 ∨ a (i+1)≤D0 ∨ a (i+2)≤D0

theorem negative (d0 : Design r t Q M D0 U0 V0 W0)
    (g : Input r t n a u) (bad : total a 0 n<t*r*n) (hit : ∃ i, a i≤D0) :
    ∃ (w : Nat → Pt) (i k : Nat) (b : Int), (∀ j, (w j).a=a j) ∧
      Walk r t Q M D0 U0 V0 W0 w (Height a r t U0) ∧
      Ledger w (Height a r t U0) M D0 V0 W0 i (i+n*k) b ∧ b<0 := by
  obtain ⟨w,f,l⟩:=inputWalk d0 g
  obtain ⟨j,m⟩:=hit
  have j0 : mark w D0 j := by unfold mark;rw [f];exact m
  obtain ⟨i,k,b,h,q⟩:=turns l g.width f ⟨j,j0⟩ bad
  exact ⟨_,_,_,_,f,l,h,q⟩

theorem uniform (d0 : Design r t Q M D0 U0 V0 W0)
    (g : Input r t n a u) (h : narrow a D0) :
    t*r*n≤total a 0 n := by
  by_cases x : total a 0 n<t*r*n
  · have hit : ∃ i, a i≤D0 := by
      rcases h 0 with v|v|v
      · exact ⟨_,v⟩
      · exact ⟨_,v⟩
      exact ⟨_,v⟩
    obtain ⟨w,i,k,b,f,_,l,e⟩:=negative d0 g x hit
    obtain ⟨s,v,⟨_,_,p,j⟩,_⟩:=charged l e
    have u1:=j (s+1) (by omega) (by omega)
    have u2:=j (s+2) (by omega) (by omega)
    have u3:=j (s+3) (by omega) (by omega)
    unfold mark at u1 u2 u3
    rw [f] at u1 u2 u3
    have :=h (s+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at this
    omega
  omega

theorem oddAll (hn : 1≤s) (hr : s+1≤r) (g : Input r (2*s+1) n a u)
    (h : narrow a (r-1)) : (2*s+1)*r*n≤total a 0 n :=
  uniform (odd hn hr) g h

theorem evenAll (hn : 1≤s) (hr : 2≤r) (hs : 3*s-1≤2*r)
    (g : Input r (2*s) n a u) (h : narrow a s) : 2*s*r*n≤total a 0 n :=
  uniform (even hn hr hs) g h

theorem forNine (hr : 5≤r) (g : Input r 9 n a u)
    (h : narrow a (r-1)) : 9*r*n≤total a 0 n :=
  oddAll (s:=4) (by decide) hr g h

theorem forTen (hr : 7≤r) (g : Input r 10 n a u)
    (h : narrow a 5) : 10*r*n≤total a 0 n :=
  evenAll (s:=5) (by decide) (by omega) (by omega) g h

theorem twelve (g : Input 12 10 n a u)
    (h : narrow a 5) : 120*n≤total a 0 n := forTen (by decide) g h
end E612.Ivy
