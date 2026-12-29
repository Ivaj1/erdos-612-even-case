import SlateGuard
import SlateLine
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

theorem glueOutside (a : Good 12 10 A) (d : Good 12 10 X) (e : Good 12 10 B)
    (t : Good 12 10 Y) (g : Scan 12 10 (expand A X) X xs Y (expand B Y))
    (h : fee xs≤ -2500) : ∃ b, way 173 173 b ∧ b<0 := by
  obtain ⟨l,m,r⟩:=three (x:=173) (by decide) (by decide) a d
  obtain ⟨i,j,k⟩:=three (x:=173) (by decide) (by decide) e t
  have p : Scan 12 10 H (outer 173) [outer 173,wall 173 A,expand A X] (expand A X) X :=
    ⟨rfl,_,l,rfl,_,m,rfl,_,r,rfl,rfl⟩
  have q : Scan 12 10 Y (expand B Y) [expand B Y,wall 173 B,outer 173] (outer 173) H :=
    ⟨rfl,_,k.rev,rfl,_,j.rev,rfl,_,i.rev,rfl,rfl⟩
  have v:=(p.cat g).cat q
  refine ⟨_,⟨_,by unfold node;omega,by unfold node;omega,_,_,_,rfl,rfl,
    rimEnd (by decide) (by decide),rimEnd (by decide) (by decide),v,rfl,rfl⟩,?_⟩
  have :=a.2.1;have :=e.2.1
  unfold fee at *
  simp [wall,solid,expand,outer]
  omega

theorem cover (p : Counter 12 10) : ∃ b, way 173 173 b ∧ b<0 := by
  obtain ⟨v,n,k,w,g,t⟩:=fromWord p
  obtain ⟨s,h,u⟩:=strip w 1 n
  have lo : fee s≤ -2500 := by rw [u];exact t
  have ne : s≠[] := by intro e;rw [e] at lo;simp [fee] at lo
  have r:=newStart (enlarge (g 0) (w 0)) h ne
  have a:=newEnd (enlarge (g _) (w (1+n)).rev) r ne
  exact glueOutside (g _) (g _) (g _) (g _) a lo
end E612.Slate
