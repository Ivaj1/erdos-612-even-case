import BankContact
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

abbrev Region := Int → Int → Prop
def upper (A B : Int) := B≤A
def lower (A B : Int) := A≤B
def everywhere (_ _ : Int) := True

inductive Road (r : Int) (P : Region) : Int → Int → Int → Int → Int → Int → Prop where
| stop {A B : Int} (h : P A B) : Road r P A B A B 0 0
| move {L x y z R p q w C D M N : Int} (h : P x L)
    (s : Window r L x y z R p q w) (t : Road r P R z C D M N) :
    Road r P x L C D (p+q+w-27+M) (max 0 (27-p-q-w)+N)

variable {P Q : Region} {C D M N U V I J : Int}

theorem ends (t : Road r P A B C D M N) : P A B ∧ P C D ∧ 0≤N := by
  induction t with
  | stop h => exact ⟨h,h,by omega⟩
  | move h s t ih => exact ⟨h,ih.2.1,by omega⟩

theorem chain (t : Road r P A B C D M N) (v : Road r P C D U V I J) :
    Road r P A B U V (M+I) (N+J) := by
  induction t with
  | stop h => simpa using v
  | move h s t ih => rw [Int.add_assoc,Int.add_assoc _ _ J]; exact .move h s (ih v)

theorem mirror (t : Road r P A B C D M N) (c : ∀ x y, P x y → Q y x) :
    Road r Q D C B A M N := by
  induction t with
  | stop h => exact .stop (c _ _ h)
  | @move L x y z R p q w C D M N h s t ih =>
    have a := chain ih (.move (c _ _ (ends t).1) (invert s) (.stop (c _ _ h)))
    rwa [show M+(w+q+p-27+0)=p+q+w-27+M by omega,
      show N+(max 0 (27-w-q-p)+0)=max 0 (27-p-q-w)+N by omega] at a

def side (P : Region) (a : Harbor.Seq) (i k : Nat) :=
  ∀ j, j≤k → P (a (i+3*j+1)) (a (i+3*j))

theorem path (s : Word 9 r a u) (cc : HalfCore.Checks r a u) (v : segment (chooseMark r a) i k) (b : side P a i k) :
    Road r P (a (i+1)) (a i) (a (i+3*k+1)) (a (i+3*k)) (net u i k) (loss u i k) := by
  induction k generalizing i with
  | zero =>
    have h := b 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,net,earn,loss,Int.sub_zero] at *
    exact .stop h
  | succ k ih =>
    have n : side P a (i+3) k := by
      intro j d
      have := b (j+1) (by omega)
      rwa [show i+3*(j+1)=i+3+3*j by omega] at this
    have h := b 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at h
    have t := Road.move h (full s cc (tail v).1) (ih (tail v).2 n)
    rw [show i+3*(k+1)=i+3+3*k by omega]
    unfold net at *
    rw [earn,loss]
    unfold diff
    rwa [show u (i+1)+u (i+2)+u (i+3)-27+(earn u (i+3) k-loss u (i+3) k)=
      max 0 (u (i+1)+u (i+2)+u (i+3)-27)+earn u (i+3) k-
        (max 0 (-(u (i+1)+u (i+2)+u (i+3)-27))+loss u (i+3) k) by omega,
      show 27-u (i+1)-u (i+2)-u (i+3)= -(u (i+1)+u (i+2)+u (i+3)-27) by omega] at t
end E612.Bank
