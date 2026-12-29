import CoralRoad
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

inductive Packed (r : Int) : Int → Int → Int → Int → Int → Int → Prop where
| stop {x L A B m : Int} (o : piece r x L A B m) : Packed r x L A B m 0
| link {x L A B m y z R p q w C D i j : Int} (o : piece r x L A B m)
    (s : Window r B A y z R p q w) (a : ¬regular p q w) (t : Packed r R z C D i j) :
    Packed r x L C D (m+(p+q+w-27+i)) (max 0 (27-p-q-w)+j)

theorem restore (hr : 16≤r) (g : Packed r x L A B i j) : Road r upper x L A B i j := by
  induction g with
  | stop o => exact read hr o
  | link o s a t ih =>
    have p:=read hr o
    have d:=Road.move (ends p).2.1 s ih
    simpa using chain p d

theorem extend (s : Window r L x y z R p q w) (a : regular p q w)
    (g : Packed r R z A B i j) : Packed r x L A B (p+q+w-27+i) (max 0 (27-p-q-w)+j) := by
  have t : max 0 (27-p-q-w)=0 := by unfold regular at a;omega
  rw [t,Int.zero_add]
  cases g with
  | stop o => exact .stop (push s a o)
  | link o s1 f u =>
    rw [←Int.add_assoc]
    exact .link (push s a o) s1 f u

theorem compress (s : Road r upper x L A B i j) : Packed r x L A B i j := by
  induction s with
  | stop v => exact .stop (.inl ⟨v,rfl,rfl,rfl⟩)
  | @move L x y z R p q w C D M N v s t ih =>
    by_cases h : regular p q w
    · exact extend s h ih
    have o : piece r x L x L 0 := .inl ⟨v,rfl,rfl,rfl⟩
    simpa only [Int.zero_add] using Packed.link o s h ih

theorem packed_iff (hr : 16≤r) :
    Road r upper x L A B i j ↔ Packed r x L A B i j :=
  ⟨compress,restore hr⟩

def toll (x L : Int) := 2*x+13*L

theorem exactPrice (s : Mix r x L h n g) :
    toll x L-toll (x-13*h-13*n-12*g) (L+h+2*n-g)=37*(h+g)-24*h := by
  unfold toll;omega

theorem fund (o : piece r x L A B m) :
    toll x L-toll A B≤37*m := by
  rcases o with ⟨h,rfl,rfl,rfl⟩|⟨h,n,g,d,rfl,rfl,rfl⟩
  · omega
  have u : 0≤h := by
    rcases d with ⟨_,v⟩|⟨a,b,c,u,v⟩
    · exact v.2.2.1
    have :=u.2.2.2.1;have :=v.2.2.1;omega
  unfold toll;omega
end E612.Coral
