import WillowFinal
import WillowTail
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3000000
variable {r t : Int} {a v : Seq} {j n : Nat}

theorem pays {P : Price} (pa : per n a)
    (s : ∀ i, ¬trail (cost r t a P) i (j+1))
    (localPay : ∀ i,hole (rounds (cost r t a P) j) i=0) :
    r*t*n≤total a 0 n := by
  have z (k l : Nat) : total (hole (rounds (cost r t a P) j)) k l=0 := by
    induction l generalizing k with
    | zero => rfl
    | succ l ih => rw [total,localPay,ih,Int.zero_add]
  have y :=finalCost pa s
  rw [z] at y
  have :=totalNonneg (remnant (rounds (cost r t a P) j))
    (by intro;unfold remnant;omega) 0 n
  omega

theorem symbolic {P : Price} (h : ∀ (l : Nat) (x y : Seq),
    0<l → per l x → per l y →
    (∀ i,1≤x i ∧ x i≤2*(t*(3*r-1))) → (∀ i,1≤y i) →
    (∀ i,x i+x (i+1)+x (i+2)=t*(3*r-1)+y (i+1)) → Checks r x y →
    ∃ j, (∀ i, ¬trail (cost r t x P) i (j+1)) ∧
      (∀ i,hole (rounds (cost r t x P) j) i=0)) :
    ¬Large.Counter r t := by
  rintro ⟨l,x,y,g,e,f,s,u,a,c,q⟩
  obtain ⟨j,w,m⟩:=h l x y g e f s u a c
  have :=pays e w m
  rw [Int.mul_comm r t] at this;omega
end E612.Willow
