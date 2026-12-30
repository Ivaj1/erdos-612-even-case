import HazelPath
namespace E612.Hazel
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable {aa uu : HalfCore.Seq}
theorem stretch (g : Input 12 10 n aa uu) (i k : Nat) (l : Int) :
    tick aa uu l (i+n*k)=tick aa uu l i+k*(total aa 0 n-120*n) := by
  unfold tick book meter
  rw [roll g.width,show i+n*k+1=i+1+n*k by omega,
    periodMul g.width,periodMul g.width,periodMul g.delta]
  have j : (k:Int)*(3*10304*(total aa 0 n-10*12*n))=30912*(k*(total aa 0 n-120*n)) :=by grind
  rw [j];omega

theorem align (g : Input 12 10 n aa uu) (i : Nat) (x : 1≤i) (v : lane aa i n) :
    120*n≤total aa 0 n := by
  have p:=run (setup g) i n x v
  rw [show i+3*n=i+n*3 by omega] at p
  have b : tick aa uu 3 i ≤tick aa uu 3 (i+n*3):=by unfold tick meter;omega
  rw [stretch g] at b
  omega

def nearest (aa : HalfCore.Seq) (i j : Nat) :=
  aa i≤5 ∧ aa j≤5 ∧ i<j ∧ ∀ p, i<p → p<j → 5<aa p

theorem paths (g : Input 12 10 n aa uu) (l : Int)
    (i j : Nat) (ip : 1≤i) (v : i≤j) (p : aa i≤5) (q : aa j≤5)
    (ok : ∀ a b, i≤a → b≤j → nearest aa a b →
       goodGap aa uu a b ∨ tick aa uu l a≤tick aa uu l b) :
    tick aa uu l i≤tick aa uu l j := by
  by_cases d : j=i
  · subst j;omega
  have k : ∃ b, i<b ∧ aa b≤5 := ⟨j,by omega,q⟩
  obtain ⟨b,⟨hb,hc⟩,u⟩:=earliest k
  have bj : b≤j:=Nat.le_of_not_gt (fun y=>u j y ⟨by omega,q⟩)
  have c : nearest aa i b :=
    ⟨p,hc,hb,fun a f g=>Int.lt_of_not_ge (fun h=>u a g ⟨f,h⟩)⟩
  have paid : tick aa uu l i≤tick aa uu l b := by
    rcases ok i b (by omega) bj c with h|h
    · have :=segment (setup g) i b ip hb p hc h
      unfold tick meter;omega
    exact h
  exact Int.le_trans paid (paths g l b j (by omega) bj hc q (fun a d z=>ok a d (by omega)))
termination_by j-i
decreasing_by all_goals omega

theorem mixed (g : Input 12 10 n aa uu) (l : Int) (i : Nat) (ip : 1≤i) (p : aa i≤5)
    (ok : ∀ a b, i≤a → b≤i+n → nearest aa a b →
       goodGap aa uu a b ∨ tick aa uu l a≤tick aa uu l b) :
    120*n≤total aa 0 n := by
  have h:=paths g l i (i+n) ip (by omega) p (by rwa [g.width]) ok
  rw [←Nat.mul_one n] at h
  have w:=stretch g i 1 l;rw [Nat.mul_one] at w h;omega

theorem eight (g : Input 12 10 n aa uu) (cover : ∀ i, ∃ j, i≤j ∧ j<i+8 ∧ aa j≤5) :
    120*n≤total aa 0 n := by
  obtain ⟨i,p,_,q⟩:=cover 1
  refine mixed g 3 i p q ?_
  intro a b _ _ c
  obtain ⟨j,v,w,z⟩:=cover (a+1)
  have h : b≤j := Nat.le_of_not_gt (fun u=>Int.not_lt_of_ge z (c.2.2.2 j (by omega) u))
  exact .inl (.inl (by omega))
end E612.Hazel
