import BankJoin
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

variable {C D M N m : Int}

theorem combined (t : Road r upper A B C D M N) : 0≤M+N := by
  induction t with
  | stop => omega
  | move _ _ _ ih => omega

theorem past (t : Road r upper A B C D M N) :
    toll r A B ≤25*(M+N) ∨
    (toll r A B≤toll r C D+25*M ∧ N=0 ∧ A-B≤C-D+50*M) := by
  induction t with
  | stop => right;omega
  | @move L x y z R p q w C D M N h s t ih =>
    have := combined t
    by_cases g : p+q+w≤27
    · have := free s.toStep g;left;omega
    have := more s.toStep (by omega)
    have := s.right;have := s.left;have := s.hp;have := s.hw
    omega

theorem coverStart (hr : 26≤r) (b : 1≤B) (h : toll r A B≤25*M+spare r) :
    tag r A B≤2*M := by
  have a := terminal (A:=A) hr b
  have p := positive (by omega : 16≤r)
  have v : need r A B≤(M:Rat) := by
    apply Rat.le_of_mul_le_mul_left _ p
    have := form (by omega : 16≤r) A B
    have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) (Rat.le_of_lt p)
    grind
  have := subround (show need r A B+need r A B≤((2*M:Int):Rat) by grind)
  unfold tag;omega

theorem fastStart (hr : 26≤r) (g : 1≤m) (v : 0≤M) (u : A-B≤50*M+48+2*m) :
    tag r A B≤2*M+m := by
  have p := positive (by omega : 16≤r)
  have a := (Beam.money (by omega : 16≤r) A B).2.2
  have b := form (by omega : 16≤r) A B
  by_cases j : m=1
  · have e : need r A B<((M+1:Int):Rat) := by
      apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt p)
      have := Int.mul_le_mul_of_nonneg_right (show 77≤3*r-1 by omega) (show 0≤M+1 by omega)
      have := Rat.intCast_lt_intCast.mpr (show A-B<(3*r-1)*(M+1) by omega)
      grind
    have := above e;unfold tag;omega
  have e : need r A B+need r A B≤((2*M+m:Int):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ p
    have := Int.mul_le_mul_of_nonneg_right (show 77≤3*r-1 by omega) (show 0≤2*M+m by omega)
    have := Rat.intCast_le_intCast.mpr (show 2*(A-B)≤(3*r-1)*(2*M+m) by omega)
    grind
  have := subround e;unfold tag;omega

theorem small (hr : 26≤r) (b : 1≤B) (t : Road r upper A B x L M N)
    (s : Window r L x y z R p q w) (e : R≤z)
    (h : 25*(N+max 0 (27-p-q-w))≤spare r) :
    Bank.share (x-L) (z-R) (p+q+w-27) (2*M-tag r A B) := by
  have f := combined t
  have j : toll r A B≤25*(M+N) ∨
      (1≤p+q+w-27 ∧ N=0 ∧ A-B≤50*M+48+2*(p+q+w-27)) := by
    rcases past t with u|⟨v,g,l⟩
    · exact Or.inl u
    by_cases k : p+q+w≤27
    · have := free s.toStep k;left;omega
    have := s.left;have := s.right;have := s.hp;have := s.hw
    right;omega
  unfold Bank.share
  rcases j with j|⟨j,g,d⟩
  · have := coverStart (M:=M-max 0 (27-p-q-w)) hr b (A:=A) (by omega)
    omega
  have := fastStart hr j (by omega : 0≤M) d;omega

theorem far (hr : 16≤r) (b : sector r A B) (t : Road r upper A B x L M N)
    (s : Window r L x y z R p q w) (e : R≤z)
    (h : 0<N) (g : 10*r+2≤x+L) :
    Bank.share (x-L) (z-R) (p+q+w-27) (2*M-tag r A B) := by
  have d : L≤x := (ends t).2.1
  have u : 27≤p+q+w := by
    by_cases k : p+q+w≤26
    · have v := (size s.toStep k).1
      unfold T at v;omega
    omega
  have l := tagBound hr b
  have v := (carry t).2.2 h
  unfold F T at v
  unfold Bank.share;omega
end E612.Bank
