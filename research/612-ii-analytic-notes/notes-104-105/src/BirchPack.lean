import BirchSave
import BriarFinal
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}
variable {F : Nat → Nat} {R : Nat → Nat → Prop}

def Packing (r t : Int) := ∀ n v (m : Nat), Pairs r t n v →
  0<m → (m:Int)=r*t*n-area v n → ∃ i, Packed (mark r n v) i (i+n) m

theorem fromMiss (hr : 3≤r) (ht : t≤r+2) (h : Pairs r t n v)
    (p : 0<m) (w : (m:Int)=r*t*n-area v n)
    (f : Next n (mark r n v) F) (b : Light f m) : Counter r t := by
  obtain ⟨z,l,s,c⟩:=separate f b
  apply transfer hr ht h (e:=(n:Int)+1) (by omega) z l (allSlots h c)
  rw [s,←w,Int.add_mul,Int.one_mul,Int.mul_comm (m:Int)];omega

theorem pack (hr : 3≤r) (ht : t≤r+2) : ¬Counter r t ↔ Packing r t := by
  constructor
  · intro u n v m h p w
    obtain ⟨F,f⟩:=start (repeats h)
    by_cases z : ∃ i, jumpTo F i m≤i+n
    · obtain ⟨i,y⟩:=z
      exact ⟨i,doable f (by intro i j l;unfold mark at l;omega) y (by omega)⟩
    apply False.elim
    apply u
    apply fromMiss hr ht h p w f
    intro i
    by_cases e : jumpTo F i m≤i+n
    · exact False.elim (z ⟨i,e⟩)
    omega
  intro b p
  obtain ⟨n,v,h,k,f⟩:=initial p
  have a : area v n<r*t*n := by
    rw [show cost v (fun _=>0)=(fun j=>(v j).a) by funext j;simp [cost], Int.mul_comm t r] at f
    exact f
  let m:=(r*t*n-area v n).toNat
  obtain ⟨i,g⟩:=b n v m h (by unfold m;omega) (by unfold m;omega)
  have e (j : Nat) : dueAt r v j≤0:=(testAt (h.at3 (j+1))).mp (k (j+1))
  have z : 1*(m:Int)≤total (fun _=>0) i (i+n-i) := (count g
    (a:=fun _=>0) (by intro;omega)
    (by intro j l hg;have :=e j;have :=e (j+n-1);unfold mark at hg;omega)).2
  have t₀ (j k : Nat) : total (fun _=>0) j k=0 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih => rw [total,ih];omega
  rw [t₀] at z;unfold m at z;omega

theorem allNine (hr : 7≤r) : ¬Counter r 9 ↔ Packing r 9 :=
  pack (by omega) (by omega)

theorem atTwelve : ¬Counter 12 10 ↔ Packing 12 10 :=
  pack (by decide) (by decide)
end E612.Birch
