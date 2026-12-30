import SpruceFold
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

def Admissible (A B C D : Rates) (x y : Nat) (e : Rat) :=
  ∀i,i≤x → i≤y → C i≤A i+e ∧ D i≤B i+e

theorem carry (a : A x≤B x) (t : Admissible A B C D x y e) :
    value C D y≤value A B x+e := by
  obtain ⟨i,g,p⟩:=selected C D y
  by_cases h : i≤x
  · obtain ⟨j,v,f⟩:=lowAt A i
    have :=lowLe C v
    have :=(t j (by omega) (by omega)).1
    have :=(t i h g).2
    have :=offer A B h;grind
  obtain ⟨j,v,f⟩:=lowAt A x
  have :=lowLe C (show j≤i by omega)
  have :=(t j v (by omega)).1
  have :=lower A B a
  grind

theorem cut (g : A x≤B x) :
    value A B x≤z ↔ ∃i,i≤x ∧ A i≤z ∧ ∀j,j<i → B j≤z := by
  constructor
  · intro t
    suffices ∀k:Nat,k≤x → A k≤z → ∃i,i≤x ∧ A i≤z ∧ ∀j,j<i → B j≤z by
      obtain ⟨i,v,f⟩:=lowAt A x
      have hl:=lower A B g
      exact this i v (by grind)
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v f
      by_cases w : ∃j,j<k ∧ A j≤z
      · obtain ⟨j,b,c⟩:=w;exact ih j b (by omega) c
      refine ⟨k,v,f,?_⟩
      intro j l
      obtain ⟨i,b,c⟩:=lowAt A j
      have d : z<A i := by
        by_cases d : A i≤z
        · exact False.elim (w ⟨_,by omega,d⟩)
        grind
      have :=offer A B (show j≤x by omega)
      grind
  rintro ⟨i,v,f,c⟩
  obtain ⟨j,u,b⟩:=selected A B x
  by_cases o : j<i
  · have :=c j o;grind
  have :=lowLe A (show i≤j by omega);grind

theorem left (g : ∀j,j≤x → B j≤z) : value A B x≤z := by
  obtain ⟨j,b,c⟩:=selected A B x;have :=g j b;grind

theorem terminal (a : A x≤B x) (v : ∀j,j≤x → A j=0) : value A B x=0 := by
  have h:=zero x (A:=A) (fun j s=>by rw [v j s];grind) a
  have t:= (cut a (z:=0)).mpr ⟨0,by omega,by rw [v 0 (by omega)];grind,by intro i j;omega⟩
  grind

theorem series (a b : Nat → Rates) (level : Nat → Nat) (bill : Nat → Rat)
    (top : ∀j,j<n → a j (level j)≤b j (level j))
    (t : ∀j,j<n → Admissible (a j) (b j) (a (j+1)) (b (j+1)) (level j) (level (j+1)) (bill (j+1)-bill j)) :
    value (a n) (b n) (level n)≤value (a 0) (b 0) (level 0)+bill n-bill 0 := by
  induction n with
  | zero => grind
  | succ n ih =>
    have :=ih (fun j v=>top j (by omega)) (fun j v=>t j (by omega))
    have :=carry (top n (by omega)) (t n (by omega));grind

end E612.Spruce
