import BirchMean
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}
variable {F : Nat → Nat} {R : Nat → Nat → Prop}

def trim (r t : Int) (v : Nat → Pt) (a : Seq) (e : Int) (i : Nat) :=
  min (a i) ((2*(t*(3*r-1))-(v i).a)*e)

theorem canTrim (p : Pairs r t n v) (h : per n a) (l : ∀ i, 0≤a i) (he : 0<e) :
    per n (trim r t v a e) ∧ (∀ i, 0≤trim r t v a e i) ∧
    total (trim r t v a e) 0 n ≤ total a 0 n := by
  have c (j k : Nat) : total (trim r t v a e) j k ≤ total a j k := by
    induction k generalizing j with
    | zero => simp [total]
    | succ k ih => rw [total,total];exact Int.add_le_add (Int.min_le_left _ _) (ih _)
  refine ⟨?_,?_,c 0 n⟩
  · intro i;unfold trim;rw [p.pv,h]
  intro i
  have m:=Int.mul_nonneg (show 0≤2*(t*(3*r-1))-(v i).a by have :=(p.at3 i).gX.2.1;omega)
    (show 0≤e by omega)
  have :=l i;unfold trim;omega

theorem keep (p : ∀ i, 0≤trim r t v a e i) (he : 0<e) (lo : e≤total a i j)
    (h : ∀ k, k<j → (v (i+k)).a<2*(t*(3*r-1))) :
    e≤total (trim r t v a e) i j := by
  have aux (i j : Nat) (h : ∀ k, k<j → (v (i+k)).a<2*(t*(3*r-1))) :
      total a i j=total (trim r t v a e) i j ∨ e≤total (trim r t v a e) i j := by
    have nn (i j : Nat) : 0≤total (trim r t v a e) i j := by
      induction j generalizing i with
      | zero => simp [total]
      | succ j ih => rw [total];exact Int.add_nonneg (p _) (ih _)
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      have g:=ih (i+1) (by intro k hk;rw [show i+1+k=i+(k+1) by omega];exact h _ (by omega))
      have a₀:=h 0 (by omega);rw [Nat.add_zero] at a₀
      have b:=Int.mul_le_mul_of_nonneg_right
        (show 1≤2*(t*(3*r-1))-(v i).a by omega) (show 0≤e by omega)
      rw [Int.one_mul] at b
      have c : a i=trim r t v a e i ∨ e≤trim r t v a e i :=by unfold trim;omega
      have :=nn (i+1) j;have :=p i
      rw [total,total];omega
  have :=aux i j h;omega

theorem free (p : Pairs r t n v) (hr : 3≤r)
    (b : 0<err r (v (i+1)) (v (i+2)) (v (i+3))) :
    (v (i+1)).a<2*(t*(3*r-1)) ∧ (v (i+2)).a<2*(t*(3*r-1)) ∧
    (v (i+3)).a<2*(t*(3*r-1)) ∧
    (0<2*r-(v (i+2)).k →
      (v i).a<2*(t*(3*r-1)) ∧ (v (i+4)).a<2*(t*(3*r-1))) := by
  have a:=p.at3 i;have g:=p.at3 (i+1);have c:=p.at3 (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at g c
  have f:=shortage g b
  have e:=g.eq;have e₁:=a.eq;have e₂:=c.eq
  have :=g.gY.2.2.1;have :=g.gX.1;have :=g.gZ.1;have :=g.gY.1
  have k:=g.gY.2.2.2.2.1
  have : (v (i+2)).u≤t*(3*r-1) := by
    have :=Int.mul_nonneg (show 0≤2*r-2 by omega) (show 0≤(v (i+2)).u by omega)
    have :=Int.mul_nonneg (show 0≤2*r-(v (i+2)).k by omega)
      (show 0≤(v (i+1)).u+(v (i+3)).u-(v (i+2)).u by omega)
    unfold err at *;grind
  refine ⟨by omega,by omega,by omega,?_⟩
  intro b₀
  have v₁:=g.l.snd;have v₂:=g.f.fst
  have p₁:=Int.mul_le_mul_of_nonneg_right (show 1≤2*r-(v (i+2)).k by omega)
    (show 0≤(v (i+1)).u by have :=g.gX.2.2.1;omega)
  have p₂:=Int.mul_le_mul_of_nonneg_right (show 1≤2*r-(v (i+2)).k by omega)
    (show 0≤(v (i+3)).u by have :=g.gZ.2.2.1;omega)
  rw [Int.one_mul] at p₁ p₂
  rw [expand] at b
  unfold alone Large.tax at v₁ v₂;omega
end E612.Birch
