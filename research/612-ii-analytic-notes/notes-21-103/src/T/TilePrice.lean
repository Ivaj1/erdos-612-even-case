import TileBill
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}
variable {X Y Z : Face} {T V : Tile} {W : Nat → Tile}
variable {p q w k j h s v x y z P Q R S N : Int}

def priceRule (r t : Int) (H : Tile → Int) : Prop :=
  ∀ T V, tight r (t*(3*r-1)) T → tight r (t*(3*r-1)) V →
     H V-H T≤bill r t T V

theorem boundPrice (hr : 2≤r) (ht : 1≤t) (h : ¬Large.Counter r t) :
    ∃ H : Tile → Int, priceRule r t H ∧
      ∀ T, tight r (t*(3*r-1)) T → -36*(t*(3*r-1))≤H T ∧ H T≤0 := by
  obtain ⟨P,i,p,a,_⟩ := prices hr ht h
  let H := fun T : Tile => 3*P T.head-mass T
  refine ⟨H,?_,?_⟩
  · intro T V u _
    have b := p T (trueLocal u)
    have y := i V.head T.last
    have z := formula r t T V
    unfold move at z
    unfold H;omega
  intro T u
  have g := trueLocal u
  have z := a T.head
  have := g.b0.1;have := g.c0.1;have := g.e0.1
  have := g.b0.2;have := g.c0.2;have := g.e0.2
  unfold H mass;omega

theorem aroundCore {H : Tile → Int} (p : priceRule r t H) (u : core r t n W) :
    0≤total (expenses r t W) 0 n := by
  have a (i k : Nat) : H (W (i+k))-H (W i)≤total (expenses r t W) i k := by
    induction k generalizing i with
    | zero => simp [total]
    | succ k ih =>
      have q := ih (i+1)
      have y : H (W (i+1))-H (W i)≤expenses r t W i :=
        p _ _ (u.2.2 i) (u.2.2 (i+1))
      rw [total,show i+(k+1)=i+1+k by omega];omega
  have c := a 0 n
  rw [u.2.1 0] at c;omega

theorem priceIff (hr : 2≤r) (ht : 1≤t) :
    ¬Large.Counter r t ↔ ∃ H, priceRule r t H := by
  constructor
  · intro h;obtain ⟨H,p,_⟩:=boundPrice hr ht h;exact ⟨H,p⟩
  rintro ⟨H,p⟩ h
  obtain ⟨n,W,a,b⟩ := compressed.mp h
  have := aroundCore p a;omega

def uses (r t : Int) (H : Int → Int → Int → Int → Int) (T : Tile) :=
  H T.b T.c T.e (compress r (t*(3*r-1)) T)

theorem labels (hr : 2≤r) (ht : 1≤t) :
    ¬Large.Counter r t ↔ ∃ H, priceRule r t (uses r t H) := by
  rw [priceIff hr ht]
  constructor
  · rintro ⟨H,p⟩
    let d:=t*(3*r-1)
    let isT := fun (b c e k : Int) (T : Tile) =>
      tight r d T ∧ T.b=b ∧ T.c=c ∧ T.e=e ∧ compress r d T=k
    have pick (b c e k : Int) : ∃ m, ∀ T, isT b c e k T → H T=m := by
      by_cases s : ∃ T, isT b c e k T
      · obtain ⟨V,h,i,j,l,u⟩ := s
        refine ⟨H V,?_⟩
        rintro T ⟨g,x,y,z,w⟩
        rw [inject hr g h (by omega) (by omega) (by omega) (by omega)]
      exact ⟨0,fun T q=>False.elim (s ⟨T,q⟩)⟩
    let G := fun b c e k => Classical.choose (pick b c e k)
    have exactH (T : Tile) (v : tight r d T) : uses r t G T=H T :=
      (Classical.choose_spec (pick T.b T.c T.e (compress r d T)) T ⟨v,rfl,rfl,rfl,rfl⟩).symm
    refine ⟨G,?_⟩
    intro T V a b
    rw [exactH T a,exactH V b]
    exact p T V a b
  rintro ⟨H,p⟩;exact ⟨_,p⟩
end E612.Fold
