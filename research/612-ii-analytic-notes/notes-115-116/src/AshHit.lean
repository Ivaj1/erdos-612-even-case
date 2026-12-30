import AshLeast
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (Range)
variable {s e : List Int}
theorem jump (h : 0≤x) (k : x+s.sum≤b) (neg : b<0)
    (g : ∀ l p : List Int, s=l++p → 0≤x+l.sum ∨ x+l.sum≤b) :
    ∃ (l p : List Int) (u : Int), s=l++u::p ∧ 0≤x+l.sum ∧ x+l.sum+u≤b := by
  induction s generalizing x with
  | nil => simp at k;omega
  | cons v s ih =>
    rcases g [v] s rfl with a|a
    · rw [List.sum_cons] at k
      simp only [List.sum_cons,List.sum_nil] at a
      have w (l p : List Int) (u : s=l++p) : 0≤x+v+l.sum ∨ x+v+l.sum≤b := by
        have j:=g (v::l) p (by simp [u])
        rw [List.sum_cons] at j
        omega
      obtain ⟨l,p,u,y,f,m⟩:=ih (x:=x+v) (by omega) (by omega) w
      exact ⟨v::l,p,u,by simp [y],by rw [List.sum_cons];omega,by rw [List.sum_cons];omega⟩
    · exact ⟨[],s,v,rfl,by simp [h],by simpa using a⟩

theorem dropPoint (hr : 2≤r) (ht : t≤r) (a : Least r t s) :
    ∃ (l p : List Int) (u : Int), s=l++u::p ∧ 0≤l.sum ∧ 0≤p.sum ∧
      2-2*t≤u ∧ u≤s.sum ∧ s.sum<0 := by
  obtain ⟨_,_,_,_,j,_,_,b⟩:=a.1
  have w (l p : List Int) (u : s=l++p) : 0≤0+l.sum ∨ 0+l.sum≤s.sum := by
    subst s;simpa using threshold hr ht a
  obtain ⟨l,p,u,y,f,m⟩:=jump (x:=0) (by omega) (by omega) b w
  have :=floor j u (by simp [y])
  have e : s.sum=l.sum+u+p.sum:=by rw [y,List.sum_append,List.sum_cons];omega
  exact ⟨l,p,u,y,by omega,by omega,this,by omega,b⟩

theorem narrow (h : Range r t) (ht : t≤r) :
    Counter r t ↔ ∃ s, Least r t s ∧ 2-2*t≤s.sum ∧ s.sum<0 := by
  constructor
  · intro g
    obtain ⟨s,a⟩:=least (beginBad h g)
    obtain ⟨_,_,_,_,_,_,u,f,b⟩:=dropPoint h.hr ht a
    exact ⟨s,a,by omega,b⟩
  rintro ⟨s,a,_⟩
  exact finishBad a.1

theorem symmetric (h : Range r t) (ht : t≤r) (g : Counter r t) :
    ∃ (A X : Pt) (n : Nat) (xs : List Pt), 1≤n ∧ xs.length=6*n ∧
    Scan r t A X xs A X ∧ 2-2*t≤Quoin.fee r t xs ∧ Quoin.fee r t xs<0 := by
  obtain ⟨s,a,k,b⟩:=(narrow h ht).mp g
  obtain ⟨_,_,_,_,j,u,z,_⟩:=a.1
  obtain ⟨xs,l,p,v⟩:=scan j
  obtain ⟨A,X,ys,_,w,e,f⟩:=double p (by intro y;subst xs;simp at l;omega) u z
  exact ⟨A,X,s.length,ys,by omega,by omega,w,by omega,by omega⟩
end E612.Ash
