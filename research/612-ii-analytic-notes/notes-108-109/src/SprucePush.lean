import SpruceLaw
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

theorem push (c : Scalar r d n a u) (b : Law r a u v n)
    (l : A≤cash v i) (g : 0≤D) (p : u i*A≤D*cash v i)
    (k₀ : 0<k) (e : k≤due v i-cash v i+A) :
    0<v (i+1) ∧ 0<D+u (i+1)-u i ∧
    u (i+2)*k≤(D+u (i+1)-u i)*cash v (i+2) := by
  have pos : 0<v (i+1) := by unfold due need at e;omega
  have z : k≤A-cash v i+v (i+1) := by unfold due need at e;omega
  have hl : u i*v (i+1)≤u (i+1)*cash v i := by
    have :=b.near i
    have :=Int.mul_le_mul_of_nonneg_left (show -v i≤cash v i by unfold cash;omega)
      (Int.le_of_lt (c.hu (i+1)))
    rw [Int.mul_neg] at this;omega
  have hr : u (i+2)*v (i+1)≤u (i+1)*cash v (i+2) := by
    have m:=b.near (i+1);rw [show i+1+1=i+2 by omega] at m
    have :=Int.mul_le_mul_of_nonneg_left (show -v (i+2)≤cash v (i+2) by unfold cash;omega)
      (Int.le_of_lt (c.hu (i+1)))
    rw [Int.mul_neg] at this;omega
  exact ⟨pos,fraction (c.hu _) (Int.le_of_lt (c.hu _)) k₀ (c.hu i)
    l g (by unfold cash;omega) z p hl hr⟩

theorem issue (c : Scalar r d n a u) (b : Law r a u v n) (x : 0<send v i) :
    0<v (i+1) ∧ 0<u (i+1)-u i ∧
    u (i+2)*send v i≤(u (i+1)-u i)*cash v (i+2) := by
  have :=push (i:=i) (A:=0) (D:=0) c b (by unfold cash;omega) (by omega) (by simp)
    x (by unfold send at *;omega)
  simpa only [Int.zero_add] using this

theorem relay (c : Scalar r d n a u) (b : Law r a u v n)
    (x : 0<send v i) (y : 0<last v i) :
    0<v (i+1) ∧ 0<v (i+3) ∧ 0<u (i+1)-u i+u (i+3)-u (i+2) ∧
    u (i+4)*last v i≤(u (i+1)-u i+u (i+3)-u (i+2))*cash v (i+4) := by
  obtain ⟨o,m,h⟩:=issue c b x
  have z:=push c b (small v i).2.1 (Int.le_of_lt m) h y (by unfold last at *;omega)
  exact ⟨o,by simpa only [Nat.add_assoc,Nat.reduceAdd] using z⟩

theorem warming (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (x : 0<v i) : 0<w i := by
  have :=b.rises i x
  have :=c.prod i
  have :=Int.mul_pos c.pm (show 0<a i-r*u i by omega)
  by_cases e : w i≤0
  · have :=Int.mul_nonneg (Int.le_of_lt (c.hu i)) (show 0≤ -w i by omega);grind
  omega

theorem room (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (i : Nat) : last v i≤cash v (i+4) := by
  by_cases j : send v i≤0
  · have m:=(small v (i+2)).2.1
    rw [show i+2+2=i+4 by omega] at m
    unfold last;unfold send at m;omega
  by_cases k : last v i≤0
  · unfold cash;omega
  obtain ⟨x,y,z,h⟩:=relay c.toScalar b (by omega : 0<send v i) (by omega)
  have a₁:=warming c b x
  have a₂:=warming c b y
  have f : Briar.Fit r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) 2 :=
    Briar.fieldFit c (by decide) (by
      intro j e
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
      · simpa using a₁
      · exact a₂)
  have d₁:=Briar.five f.rank (f.lo 1 (by decide)) (f.hi 0 (by decide)) (f.hi 1 (by decide))
    (f.neg 0 (by decide)) (f.pos 0 (by decide)) (f.pos 1 (by decide)) (f.neg 2 (by decide))
    (f.odd 0 (by decide)) (f.even 0 (by decide)) (f.odd 1 (by decide))
  simp only [oddAt,evenAt,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,Nat.add_assoc] at d₁
  have :=Int.mul_le_mul_of_nonneg_right
    (show u (i+1)-u i+u (i+3)-u (i+2)≤u (i+4) by omega)
    (show 0≤cash v (i+4) by unfold cash;omega)
  by_cases t : cash v (i+4)<last v i
  · have :=Int.mul_pos (c.hu (i+4)) (show 0<last v i-cash v (i+4) by omega)
    rw [Int.mul_sub] at this;omega
  omega

end E612.Spruce
