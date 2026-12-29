import CoralJoin
import BankRoad
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem eqRoad {M N : Int} (s : Road r upper x L A B M N) (f : X=A) (j : Y=B)
    (u : a=M) (v : b=N) : Road r upper x L X Y a b := by rwa [f,j,u,v]

theorem whole (s : Mix r x L h n g) :
    Road r upper x L (x-13*h-13*n-12*g) (L+h+2*n-g) (h+g) 0 := by
  induction s with
  | stop ok lo hi => simpa using (Road.stop (r:=r) (P:=upper) hi)
  | H v t ih =>
    have w:=v.2
    have :=Road.move (show upper _ _ by unfold upper;omega) v.1 ih
    apply eqRoad this <;> omega
  | N v t ih =>
    have w:=v.2
    have :=Road.move (show upper _ _ by unfold upper;omega) v.1 ih
    apply eqRoad this <;> omega
  | G v t ih =>
    have w:=v.2
    have :=Road.move (show upper _ _ by unfold upper;omega) v.1 ih
    apply eqRoad this <;> omega

def regular (p q w : Int) :=
  (p=13 ∧ q=14 ∧ w=1) ∨ (p=12 ∧ q=14 ∧ w=1) ∨ (p=14 ∧ q=13 ∧ w=1)

def piece (r x L A B m : Int) :=
  (L≤x ∧ A=x ∧ B=L ∧ m=0) ∨
  ∃ h n g, scheme r x L h n g ∧ A=x-13*h-13*n-12*g ∧ B=L+h+2*n-g ∧ m=h+g

theorem read (hr : 16≤r) (o : piece r x L A B m) : Road r upper x L A B m 0 := by
  rcases o with ⟨lo,rfl,rfl,rfl⟩|⟨h,n,g,d,rfl,rfl,rfl⟩
  · exact .stop lo
  exact whole ((mix_iff hr).2 d)

theorem load (hr : 16≤r) (s : sector r x L) (lo : 1≤L) (o : piece r x L A B m) :
    ∃ h n g, Mix r x L h n g ∧ A=x-13*h-13*n-12*g ∧ B=L+h+2*n-g ∧ m=h+g := by
  rcases o with ⟨hi,rfl,rfl,rfl⟩|⟨h,n,g,d,rfl,rfl,rfl⟩
  · exact ⟨0,0,0,.stop s lo hi,by omega⟩
  exact ⟨h,n,g,(mix_iff hr).2 d,by omega⟩

theorem push (s : Window r L x y z R p q w) (a : regular p q w)
    (o : piece r R z A B m) : piece r x L A B (p+q+w-27+m) := by
  have b:=(ends (read s.hr o)).1
  unfold upper at b
  obtain ⟨h,n,g,i,j,t,u⟩:= load s.hr s.finish s.hz o
  have l:=s.left; have rr:=s.right; have tri:=s.triple
  right
  rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show y=27*r+5-x-(L+2-1) by omega,show R=x-13 by omega,show z=L+2-1 by omega] at s
    have v : valid r x L 1:=⟨s,by omega⟩
    exact ⟨h+1,n,g,splitMix (.H v (by apply eqMix i <;> omega)),by omega⟩
  · rw [show y=27*r+5-x-(L+2-0) by omega,show R=x-13 by omega,show z=L+2-0 by omega] at s
    have v : valid r x L 0:=⟨s,by omega⟩
    exact ⟨h,n+1,g,splitMix (.N v (by apply eqMix i <;> omega)),by omega⟩
  rw [show y=27*r+5-x-L by omega,show R=x-12 by omega,show z=L-1 by omega] at s
  have v : turn r x L:=⟨s,by omega⟩
  exact ⟨h,n,g+1,splitMix (.G v (by apply eqMix i <;> omega)),by omega⟩
end E612.Coral
