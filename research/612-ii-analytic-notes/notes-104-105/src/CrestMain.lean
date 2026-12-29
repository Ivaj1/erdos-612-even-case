import CrestSegment
namespace E612.Crest
open E612.Beach
open Large Quoin
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i m : Int} {n : Nat}
variable {H J K M N : Pt} {a p q : Int}
variable {n₀ v₀ h₀ h k l o s u : Int}

theorem exchange (rank : 400*m≤r) (p : 1≤m) :
    Shift r 9 (pt r 0) (pt r 1) (pt r 2) (pt r 3) (pt r 4) (pt r 5) (pt r 6)
      2 2 r (7*r/10) (7*r/10) := by
  have a : 100*(pt r 0).k≤128*r :=
    (position rank p (show 0≤(0:Int) by decide) (by omega)).2.1
  have b : 100*(pt r 6).k≤128*r :=
    (position rank p (show 0≤(6:Int) by decide) (by omega)).2.1
  constructor
  all_goals first | omega | (simp [width,pt,pulse,wave,stage];omega)

theorem bypass (rank : 400*m≤r) (p : 1≤m) (e : (n:Int)+6=6*m) :
    detour r 9 (pt r 0) (pt r 1) (seg r 1 (n+5)) (pt r (6*m-1)) (pt r (6*m)) := by
  have c:=position rank p (show 0≤(0:Int) by decide) (by omega)
  have d:=position rank p (show 0≤(6:Int) by decide) (by omega)
  have q:=position rank p (show 0≤6*m by omega) (by omega)
  have f: flank r 9 (pt r 0).a (pt r 1).a [] (pt r 0) (pt r 1):=
    ⟨⟨c.1.1,c.1.2.1⟩,c.1,.inl ⟨rfl,rfl,rfl⟩⟩
  have w : flank r 9 (pt r (6*m)).a (pt r (6*m-1)).a
      (seg r 6 n).reverse (pt r 6) (pt r 5) := by
    refine ⟨⟨q.1.1,q.1.2.1⟩,d.1,?_⟩
    by_cases y : n=0
    · subst n;rw [show 6*m=6 by omega];exact .inl ⟨by simp [seg],rfl,rfl⟩
    have t₀:=scan rank p (show 1≤(6:Int) by decide) (show 6+(n:Int)≤6*m by omega)
    rw [show 6+↑n=6*m by omega] at t₀
    exact .inr ⟨by have :=length r 6 n;intro u;rw [List.reverse_eq_nil_iff] at u;rw [u] at this;simp at this;omega,
      _,_,rfl,rfl,light rank p (by omega) (by omega) (by omega),reverseScan t₀⟩
  have e₁:=trade (show Range r 9 from ⟨by omega,by decide⟩) f w
    (checks rank p (show 1≤(1:Int) by decide) (by omega))
    (checks rank p (show 1≤(2:Int) by decide) (by omega))
    (checks rank p (show 1≤(3:Int) by decide) (by omega))
    (checks rank p (show 1≤(4:Int) by decide) (by omega))
    (checks rank p (show 1≤(5:Int) by decide) (by omega))
    (exchange rank p)
  rw [List.reverse_reverse] at e₁
  exact e₁

theorem family (rank : 400*m≤r) (p : 1≤m) (e : (n:Int)+6=6*m) :
    openArc r 9 (pt r 0) (pt r 1) (seg r 1 (n+5)) (pt r (6*m-1)) (pt r (6*m)) ∧
    Alt r (seg r 1 (n+5)) ∧
    detour r 9 (pt r 0) (pt r 1) (seg r 1 (n+5)) (pt r (6*m-1)) (pt r (6*m)) ∧
    (∀ (i : Int) (v : Nat) (k b s : Int), 1≤i → 0<v → i+↑v≤6*m → 0≤k → 10*k≤11*r →
      Route r 9 k (wave r (i-1)) (wave r i) (wave r (i+v-1)) (wave r (i+v)) s b →
      s<v → fee r 9 (seg r i v)<b) := by
  refine ⟨?_,alternates rank p (by decide) (by omega) (by decide) (by omega),bypass rank p e,
     fun _ _ _ _ _ a o u b l v w=>sectionCost rank a o u b l v w⟩
  have c:=position rank p (show 0≤(0:Int) by decide) (by omega)
  have q:=position rank p (show 0≤6*m by omega) (by omega)
  have t₀:=scan rank p (show 1≤(1:Int) by decide) (show 1+↑(n+5)≤6*m by omega)
  rw [show 1+↑(n+5)=6*m by omega] at t₀
  exact ⟨⟨c.1.1,c.1.2.1⟩,⟨q.1.1,q.1.2.1⟩,light rank p (by decide) (by omega) (by decide),
    light rank p (by omega) (by omega) (by omega),by simp [seg],t₀⟩
end E612.Crest
