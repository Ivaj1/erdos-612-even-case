import BriarEconomy
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t M : Int} {a u g : Seq} {i k n j m : Nat}

theorem capsWord (f : Field r d M n a u g) (i k : Nat) :
    Caps r (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) k := by
  intro j hj
  unfold evenAt oddAt
  rw [show i+2*(j+1)=i+2*j+2 by omega]
  exact ⟨f.pair (i+2*j+1),f.pair _⟩

theorem component (f : Field r (t*(3*r-1)) M n a u g) (ht : 1≤t)
    (v : 0<k) (hh : ∀ j, j<k → 0<g (i+2*j+1))
    (p : 0<gain (oddAt u i) (evenAt u i) 0 k) :
    ∃ m : Nat, k=3*m+1 ∧
      gain (oddAt u i) (evenAt u i) 0 k + 4*m+3≤3*t ∧
      ∀ j : Nat, j≤m → gain (oddAt u i) (evenAt u i) 0 k+2*m ≤
         u (i+6*j+1)-u (i+6*j)-u (i+6*j+2) := by
  have s:=fieldFit f v hh
  obtain ⟨m,e,z⟩:=spine s (by omega) p
  subst k
  have l:=f.triple (i+n-1)
  have :=f.pos
  rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,f.pa,f.pa,f.pu] at l
  have b:=f.triple i
  have :=f.wide (i+n-1)
  have left' : r*0 + oddAt u i 0-evenAt u i 0 < evenAt a i (0+1) := by
    simp only [evenAt,oddAt,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Int.mul_zero];omega
  have w (j : Nat) : oddAt u i j-evenAt u i (j+1)<evenAt a i j := by
    have e₁:=f.triple (i+2*j)
    have e₂:=f.triple (i+2*j+1)
    have :=f.wide (i+2*j+1+2)
    unfold oddAt evenAt;rw [show i+2*(j+1)=i+2*j+2 by omega]
    rw [show i+2*j+1+1=i+2*j+2 by omega] at e₂;omega
  have h:=economy s ht (capsWord f _ _) (by omega) p left' (w _)
  have :=s.lo (0+1) (by omega)
  have :=s.lo (0+3*m) (by omega)
  refine ⟨m,rfl,by omega,?_⟩
  intro j hj
  have y := z j hj
  simp only [oddAt,evenAt,Nat.zero_add] at y
  rw [show i+2*(3*j+1)=i+6*j+2 by omega,show i+2*(3*j)=i+6*j by omega] at y
  exact y

theorem nine33 (f : Field r (9*(3*r-1)) M n a u g)
    (v : 0<k) (hh : ∀ j, j<k → 0<g (i+2*j+1))
    (p : 0<gain (oddAt u i) (evenAt u i) 0 k) : 2*k+1≤33 := by
  obtain ⟨m,b,c,_⟩:=component f (by decide) v hh p;omega
end E612.Briar
