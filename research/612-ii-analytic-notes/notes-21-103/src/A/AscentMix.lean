import AscentMixed
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

variable {j : Nat}
def long (r : Int) (n : Nat) :=
  12310*r+42224<5824*(n:Int) ∧ 13038*r-43784<5824*(n:Int) ∧
  (∀ k : Nat, n=3*k → 6530*r-17264<5824*(k:Int)) ∧
  (∀ k : Nat, n=3*k+1 → 4346*r-16536<5824*(k:Int) ∧ 12310*r+36400<17472*(k:Int)) ∧
  (∀ k : Nat, n=3*k+2 → 5802*r-23088<5824*(k:Int) ∧ 16678*r+10864<17472*(k:Int))

theorem length (s : Word r a u) (neg : net r a i n<0)
    (l : small r a i) (f : small r a (i+n)) : long r n := by
  have h:=s.hr
  have e : 12310*r+42224<5824*(n:Int) ∧ 13038*r-43784<5824*(n:Int) := by
    obtain ⟨k,v⟩|⟨k,v⟩|⟨k,v⟩:=tricho n
    · subst n;have :=zeroGap s neg l f;omega
    · subst n;have :=oneGap s neg l f;omega
    · subst n;have :=twoGap s neg l f;omega
  refine ⟨e.1,e.2,?_,?_,?_⟩
  · intro k v;subst n;exact zeroGap s neg l f
  · intro k v;subst n;exact oneGap s neg l f
  · intro k v;subst n;exact twoGap s neg l f

theorem split (s : Word r a u) (neg : net r a j n<0)
    (l : small r a j) (f : small r a (j+n)) :
    ∃ i t, j≤i ∧ i+t≤j+n ∧ small r a i ∧ small r a (i+t) ∧ net r a i t<0 ∧
      long r t ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases g : ∃ m, j<m ∧ m<j+n ∧ small r a m
    · obtain ⟨m,h0,h1,w⟩ := g
      let x := m-j
      let y := n-x
      have h2 : m=j+x := by unfold x; omega
      have h3 : n=x+y := by unfold y; omega
      have h4 : net r a j n=net r a j x+net r a m y := by
        conv => lhs; rw [h3,joinNet,←h2]
      by_cases v : net r a j x<0
      · obtain ⟨i,t,s1,s2,s3⟩ := ih x (by omega) v l (by rwa [←h2])
        exact ⟨i,t,s1,by omega,s3⟩
      obtain ⟨i,t,s1,s2,s3⟩ := ih y (by omega) (j:=m) (by omega) w
        (by rw [show m+y=j+n by omega]; exact f)
      exact ⟨i,t,by omega,by omega,s3⟩
    have h := length s neg l f
    exact ⟨j,n,by omega,by omega,l,f,neg,h,fun m x y v => g ⟨m,x,y,v⟩⟩


theorem escape (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    ∃ i t, t≤n ∧ small r a i ∧ small r a (i+t) ∧ net r a i t<0 ∧ long r t ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  obtain ⟨j,l,_⟩:=critical s pa pu bad
  obtain ⟨e,_,q,_⟩:=round (r:=r) pa j
  have f : small r a (j+n) := by unfold small;rw [q];exact l
  have z : net r a j n<0 := by
    unfold net D;rw [show j+n+1=j+1+n by omega,pa,pa,e];omega
  obtain ⟨i,t,w,v,y⟩:=Ascent.split s z l f
  exact ⟨i,t,by omega,y⟩
end E612.Ascent
