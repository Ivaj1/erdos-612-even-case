import ShoreStart
namespace E612.Shore
open Bridge Hill Bank
set_option maxHeartbeats 3500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D i j : Int}
variable {u v a b c f t : Series} {k jn n : Nat} {M N : Int}

open Reef

theorem fewer (s : Loss r n a b t) (w : Trail r n a b u) (d : mass a b u n≤mass a b t n) :
    Loss r n a b u := by
  obtain ⟨y,z,R,p,q,w',v,e,c,f⟩:=s.bad
  refine ⟨w,⟨y,z,R,p,q,w',v,e,c,?_⟩⟩
  unfold Bank.share at *;omega

theorem positiveQ (s : Trail r n a b t) :
    0≤HalfCore.total t 0 n := by
  induction n with
  | zero => rw [HalfCore.total];omega
  | succ n ih =>
    have :=ih (trim s (by omega))
    have := (s.go n (by omega)).hq
    rw [HalfCore.join];simp only [HalfCore.total,Nat.zero_add];omega

def smallest (r : Int) (n : Nat) (t : Series) :=
  ∀ a b u, Loss r n a b u → HalfCore.total t 0 n≤HalfCore.total u 0 n

theorem byQ (s : Loss r n a b t) :
    ∃ u v f, Loss r n u v f ∧ smallest r n f := by
  let P:=fun j => ∃ u v f, Loss r n u v f ∧ (HalfCore.total f 0 n).toNat=j
  have e : P (HalfCore.total t 0 n).toNat := ⟨a,b,t,s,rfl⟩
  obtain ⟨j,⟨u,v,f,g,eq⟩,w⟩:=short P e
  refine ⟨u,v,f,g,?_⟩
  intro c x h z
  have :=positiveQ z.line
  by_cases e : HalfCore.total h 0 n<HalfCore.total f 0 n
  · exact False.elim (w _ (by show (HalfCore.total h 0 n).toNat<j;omega)
      ⟨_,_,_,z,rfl⟩)
  omega

theorem alter (t : Series) (q : Int) (i : k<n) :
    HalfCore.total (splice t k q) 0 n=HalfCore.total t 0 n-t k+q := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [HalfCore.join,HalfCore.join t]
    simp only [HalfCore.total,Nat.zero_add,Int.add_zero]
    by_cases e : k=n
    · subst k
      have g : ∀ j, j≤n → HalfCore.total (splice t n q) 0 j=HalfCore.total t 0 j := by
        intro j h
        induction j with
        | zero => rfl
        | succ j ind =>
          rw [HalfCore.join,HalfCore.join t,ind (by omega)]
          simp only [HalfCore.total,Nat.zero_add,splice,ite_eq_right (by omega : j≠n)]
      rw [g n (by omega)];simp only [splice,ite_true];omega
    rw [ih (by omega)]
    simp only [splice,ite_eq_right (by omega : n≠k)];omega

theorem each (s : Loss r n a b t) (z : smallest r n t) (i : k<n)
    (h : pivot r q (a k) (b k) (a (k+1)) (b (k+1))) :
    t k≤q := by
  by_cases l : q<t k
  · have g : Trail r n a b (splice t k q) := by
      refine ⟨s.line.on,?_⟩
      intro j y
      by_cases c : j=k
      · subst j;simp only [splice,ite_true];exact h
      simp only [splice,ite_eq_right c];exact s.line.go j y
    have e:= alter t q i
    have := z _ _ _ (fewer s g (by unfold mass;omega))
    omega
  omega

theorem minimalQ (s : Loss r n a b t) (z : smallest r n t) (i : k<n) :
    t k≤max 14 (max (a k-a (k+1)+14) (b (k+1)-b k+14)) := by
  let q:=max 14 (max (a k-a (k+1)+14) (b (k+1)-b k+14))
  have f:=s.line.go k i
  have l : 14≤q := by unfold q;omega
  have g := enough f.hr l
  have u : 14≤b k+q-b (k+1) := by unfold q;omega
  have w : 14≤a (k+1)+q-a k := by unfold q;omega
  have c := f.start;have d:=f.finish
  unfold sector at c d
  have ha:=f.hx;have hb:=f.hL;have hc:=f.hR;have hd:=f.hz
  have r0:=f.hr
  have y : ∀ x z p, 1≤x → x≤14*r → 1≤z → 14≤p → fit r q x z p := by
    intro x z p hx hs hz hp
    have b:=top hx (by omega : 1≤p) (show x≤r*p by
      have :=Int.mul_le_mul_of_nonneg_left hp (show 0≤r by omega);omega)
    have k0:= (bounds hx (by omega : 1≤p)).1
    have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤r-1 by omega)
    have := Int.mul_nonneg (show 0≤p-14 by omega) (show 0≤cl x p by omega)
    have := Int.mul_nonneg (show 0≤q-14 by omega) (show 0≤r-cl x p by omega)
    unfold fit H;grind
  apply each s z i
  exact (criterion f.hr l ha hb hc hd f.start f.finish).mpr
    ⟨y _ _ _ ha (by omega) hd u,y _ _ _ hd (by omega) ha w⟩
end E612.Shore
