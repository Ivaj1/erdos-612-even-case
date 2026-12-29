import QuoinBudget
namespace E612.Quoin
open Large HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d T L x z R f g y b c j : Int} {W : Cost}
variable {X Y Z A B C U V : Pt} {xs ys : List Pt} {i n : Nat}

def values (r t T j L x v : Int) :=
  v=bound T j x L ∨ ∃ z R b, arc r t L x z R b ∧ v=b+bound T j R z
def correct (r t T j : Int) (P : Cost) :=
  fits r t P ∧ ∀ L x, t-bound T j L x≤P L x ∧ P L x≤bound T j x L

theorem minInt {p : Int → Prop} (l : ∀ i, p i → b≤i) (e : p c) :
    ∃ v, p v ∧ ∀ i, p i → v≤i := by
  suffices ∀ n : Nat, ∀ c, p c → c-b≤(n:Int) → ∃ v, p v ∧ ∀ i, p i → v≤i from
    this (c-b).toNat c e (by omega)
  intro n
  induction n with
  | zero =>
    intro d a h
    exact ⟨d,a,fun i w=>by have :=l i w;omega⟩
  | succ n ih =>
    intro d a h
    by_cases v : ∃ i, p i ∧ i<d
    · obtain ⟨i,p1,i1⟩:=v;exact ih i p1 (by omega)
    exact ⟨d,a,fun i g=>Int.le_of_not_gt (fun z=>v ⟨i,g,z⟩)⟩

theorem envelope (h : Clock r t T j) (p : ¬Counter r t) :
    ∃ P, correct r t T j P ∧ ∀ L x, values r t T j L x (P L x) := by
  have b1 (L x v : Int) (u : values r t T j L x v) : t-bound T j L x≤v := by
    rcases u with e|⟨z,R,b,a,f⟩
    · have :=h.pay;unfold bound at *;omega
    have :=shared h p a;omega
  have get (L x : Int) : ∃ v, values r t T j L x v ∧ ∀ i, values r t T j L x i → v≤i :=
    minInt (b1 L x) (show values r t T j L x (bound T j x L) from .inl rfl)
  let P (L x : Int):=Classical.choose (get L x)
  have f (L x : Int) : values r t T j L x (P L x) ∧ ∀ i, values r t T j L x i → P L x≤i :=
    Classical.choose_spec (get L x)
  refine ⟨P,⟨?_,fun L x=>⟨b1 _ _ _ (f L x).1,(f L x).2 _ (.inl rfl)⟩⟩,fun L x=>(f L x).1⟩
  intro L x z R b a
  have u : values r t T j L x (b+P z R) := by
    rcases (f z R).1 with e|⟨y,c,g,k,w⟩
    · exact .inr ⟨z,R,b,a,by omega⟩
    exact .inr ⟨y,c,b+g,Quoin.append a k,by omega⟩
  have :=(f L x).2 _ u;omega

theorem highest (h : correct r t T j W) (u : values r t T j L x f) :
    W L x≤f := by
  rcases u with e|⟨z,R,b,a,g⟩
  · have :=(h.2 L x).2;omega
  have :=h.1 L x z R b a
  have :=(h.2 z R).2;omega
end E612.Quoin
