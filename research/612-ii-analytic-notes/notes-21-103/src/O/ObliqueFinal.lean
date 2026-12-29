import ObliqueEnd
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Int → Int} {j : Nat}
def amount (P : Int → Int) (r : Int) (a : HalfCore.Seq) (j n : Nat) :=
  Excursion.E r a j n-P (D a j)+P (D a (j+n))
theorem joinAmount (P : Int → Int) (r : Int) (a : HalfCore.Seq) (i k n : Nat) :
    amount P r a i (k+n)=amount P r a i k+amount P r a (i+k) n := by
  unfold amount Excursion.E
  rw [join,show i+1+k=i+k+1 by omega,show i+(k+n)=i+k+n by omega,
      show ((k+n:Nat):Int)=(k:Int)+(n:Int) by omega]
  grind

theorem split (s : Word r a u) (neg : amount P r a j n<0)
    (l : small r a j) (f : small r a (j+n)) :
    ∃ i t, j≤i ∧ i+t≤j+n ∧ small r a i ∧ small r a (i+t) ∧ amount P r a i t<0 ∧
      0<t ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases g : ∃ m, j<m ∧ m<j+n ∧ small r a m
    · obtain ⟨m,h0,h1,w⟩ := g
      let x := m-j
      let y := n-x
      have h2 : m=j+x := by unfold x; omega
      have h3 : n=x+y := by unfold y; omega
      have h4 : amount P r a j n=amount P r a j x+amount P r a m y := by
        conv => lhs; rw [h3,joinAmount,←h2]
      by_cases v : amount P r a j x<0
      · obtain ⟨i,t,s1,s2,s3⟩ := ih x (by omega) v l (by rwa [←h2])
        exact ⟨i,t,s1,by omega,s3⟩
      obtain ⟨i,t,s1,s2,s3⟩ := ih y (by omega) (j:=m) (by omega) w
        (by rw [show m+y=j+n by omega]; exact f)
      exact ⟨i,t,by omega,by omega,s3⟩
    have h : 0<n := by
      by_cases e : n=0
      · subst n;simp [amount,Excursion.E,total] at neg;omega
      omega
    exact ⟨j,n,by omega,by omega,l,f,neg,h,fun m x y v => g ⟨m,x,y,v⟩⟩


theorem obstruction (hr : 120≤r) (P : Int → Int) :
    ∃ (n i t : Nat) (a u : HalfCore.Seq), 0<t ∧ i+t≤n ∧ Word r a u ∧ per n a ∧ per n u ∧
      (∀ j, a j≤2*(27*r-9)) ∧ small r a i ∧ small r a (i+t) ∧
      Excursion.E r a i t<P (D a i)-P (D a (i+t)) ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  apply Classical.byContradiction
  intro reject
  apply impossible hr P
  intro d b c k
  obtain ⟨n,m,a,u,w,le,s,pa,pu,size,l,f,v,t,e⟩:=k
  by_cases z : P d-P b≤c
  · exact z
  have neg : amount P r a 0 m<0 := by unfold amount;rw [Nat.zero_add,e,v,t];omega
  rw [←Nat.zero_add m] at f
  obtain ⟨i,h,_,l0,l1,l2,g,h0,h1⟩:=Oblique.split s neg l f
  unfold amount at g
  exact False.elim (reject ⟨n,i,h,a,u,h0,by omega,s,pa,pu,size,l1,l2,by omega,h1⟩)

theorem limitation (hr : 120≤r) :
    ∃ (n i t : Nat) (a u : HalfCore.Seq), 0<t ∧ i+t≤n ∧ Word r a u ∧ per n a ∧ per n u ∧
      (∀ j, a j≤2*(27*r-9)) ∧ small r a i ∧ small r a (i+t) ∧
      Ascent.net r a i t<0 ∧ Ascent.long r t ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  obtain ⟨n,i,t,a,u,g,h,s,pa,pu,size,l,f,w,v⟩:=
    obstruction hr (fun j=>Ascent.price r j/728)
  have e : Ascent.net r a i t<0 := by unfold Ascent.net;omega
  exact ⟨n,i,t,a,u,g,h,s,pa,pu,size,l,f,e,Ascent.length s e l f,v⟩
end E612.Oblique
