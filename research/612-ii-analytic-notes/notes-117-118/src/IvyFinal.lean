import IvySettle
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

def frequent (a : HalfCore.Seq) (D0 : Int) :=
    ∀ i, a i≤D0 ∨ a (i+1)≤D0 ∨ a (i+2)≤D0 ∨ a (i+3)≤D0

theorem inFour (d0 : Design r t Q M D0 U0 V0 W0)
    (pay : pays4 r t M D0 U0 V0 W0)
    (g : Input r t n a u) (h : frequent a D0) :
    t*r*n≤total a 0 n := by
  by_cases x : total a 0 n<t*r*n
  · have hit : ∃ i, a i≤D0 := by
      rcases h 0 with v|v|v|v
      · exact ⟨_,v⟩
      · exact ⟨_,v⟩
      · exact ⟨_,v⟩
      exact ⟨_,v⟩
    obtain ⟨w,i,k,f,p,_,y⟩:=debtLoop d0 g x hit
    obtain ⟨_,o,_,q⟩:=y 0
    obtain ⟨s,v,⟨_,_,_,j⟩,e,_⟩:=longer p pay (by have :=d0.u;omega) o q
    have u1:=j (s+1) (by omega) (by omega)
    have u2:=j (s+2) (by omega) (by omega)
    have u3:=j (s+3) (by omega) (by omega)
    have u4:=j (s+4) (by omega) (by omega)
    unfold mark at u1 u2 u3 u4
    rw [f] at u1 u2 u3 u4
    have :=h (s+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at this
    omega
  omega

theorem nineFour (hr : 16≤r) (g : Input r 9 n a u)
    (h : frequent a (r-6)) : 9*r*n≤total a 0 n :=
  inFour (nineWide hr) (fun v => jumpNine hr v) g h

theorem twelveFour (g : Input 12 10 n a u)
    (h : frequent a 5) : 120*n≤total a 0 n :=
  inFour perfect (fun v => jumpTwelve v) g h
end E612.Ivy
