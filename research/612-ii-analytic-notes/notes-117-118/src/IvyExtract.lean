import IvyBook
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem firstSpace (h : n≤l) (a : mark w D0 n) (e : mark w D0 l)
    (v : ¬Covered w D0 n l) :
    ∃ i j, n≤i ∧ Covered w D0 n i ∧ long w D0 i j ∧ j≤l := by
  let P := fun i => n≤i ∧ i+3≤l ∧ ¬ mark w D0 (i+1) ∧ ¬mark w D0 (i+2) ∧ ¬mark w D0 (i+3)
  have k : ∃ i, P i := by
    by_cases g : ∃ i, P i
    · exact g
    exact False.elim (v (fun i z u=>by
      by_cases p : mark w D0 (i+1)
      · exact .inl p
      by_cases q : mark w D0 (i+2)
      · exact .inr (.inl q)
      exact .inr (.inr (Classical.byContradiction (fun t=>g ⟨i,z,u,p,q,t⟩)))))
  obtain ⟨i,⟨hi,il,x,y,z⟩,b⟩:=earliest k
  have f : mark w D0 i := by
    by_cases g : i=n
    · rw [g];exact a
    exact Classical.byContradiction (fun u=>b (i-1) (by omega)
      ⟨by omega,by omega,by rwa [show i-1+1=i by omega],
        by rwa [show i-1+2=i+1 by omega],by rwa [show i-1+3=i+2 by omega]⟩)
  have c : Covered w D0 n i := by
    intro j u d
    by_cases p : mark w D0 (j+1)
    · exact .inl p
    by_cases q : mark w D0 (j+2)
    · exact .inr (.inl q)
    exact .inr (.inr (Classical.byContradiction
      (fun t=>b j (by omega) ⟨u,by omega,p,q,t⟩)))
  have l0 : ∃ j, i<j ∧ mark w D0 j:=⟨l,by omega,e⟩
  obtain ⟨j,⟨d,m⟩,s⟩:=earliest l0
  have r0 : i+4≤j := by
    by_cases p : j=i+1
    · rw [p] at m;contradiction
    by_cases p : j=i+2
    · rw [p] at m;contradiction
    by_cases p : j=i+3
    · rw [p] at m;contradiction
    omega
  exact ⟨i,j,hi,c,⟨f,m,r0,fun t p q u=>s t q ⟨p,u⟩⟩,
    Nat.le_of_not_gt (fun k=>s l k ⟨by omega,e⟩)⟩

theorem splitAll (lev : Nat → Int) (M V0 W0 : Int) {n l : Nat}
    (p : n≤l) (a : mark w D0 n) (c : mark w D0 l) (d : ¬mark w D0 (l+1)) :
    ∃ b, Ledger w lev M D0 V0 W0 n l b := by
  by_cases h : Covered w D0 n l
  · exact ⟨0,.done p a c d h⟩
  obtain ⟨i,j,f,t,g,u⟩:=firstSpace p a c h
  have v:=g.2.2.1
  obtain ⟨b,m⟩:=splitAll lev M V0 W0 (n:=j) u g.2.1 c d
  exact ⟨_,.addGap f a t g m⟩
termination_by l-n
decreasing_by all_goals omega

theorem charged (v : Ledger w lev M D0 V0 W0 n l b) (x : b<0) :
    ∃ i j, long w D0 i j ∧ billGap w lev M D0 V0 W0 i j<0 := by
  induction v with
  | done => omega
  | @addGap n i j l b f a h u _ ih =>
    by_cases g : b<0
    · exact ih g
    exact ⟨i,j,u,by omega⟩
end E612.Ivy
