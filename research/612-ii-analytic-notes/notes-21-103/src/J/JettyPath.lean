import JettyCut
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

inductive Track (r : Int) (P : Region) : Int → Int → Int → Int → Int → Int → Prop where
| stop {A B : Int} (h : P A B) : Track r P A B A B 0 0
| move {L x y z R p q w C D M N : Int} (h : P x L)
    (limit : q<118) (s : Window r L x y z R p q w) (t : Track r P R z C D M N) :
    Track r P x L C D (p+q+w-27+M) (max 0 (27-p-q-w)+N)

variable {P Q : Region} {U V : Int}

theorem ends (t : Track r P A B C D M N) : P A B ∧ P C D ∧ 0≤N := by
  induction t with
  | stop h => exact ⟨h,h,by omega⟩
  | move h l s t ih => exact ⟨h,ih.2.1,by omega⟩

theorem chain (t : Track r P A B C D M N) (v : Track r P C D U V I J) :
    Track r P A B U V (M+I) (N+J) := by
  induction t with
  | stop h => simpa using v
  | move h l s t ih => rw [Int.add_assoc,Int.add_assoc _ _ J]; exact .move h l s (ih v)

theorem mirror (t : Track r P A B C D M N) (c : ∀ x y, P x y → Q y x) :
    Track r Q D C B A M N := by
  induction t with
  | stop h => exact .stop (c _ _ h)
  | @move L x y z R p q w C D M N h l s t ih =>
    have a := chain ih (.move (c _ _ (ends t).1) l (invert s) (.stop (c _ _ h)))
    rwa [show M+(w+q+p-27+0)=p+q+w-27+M by omega,
      show N+(max 0 (27-w-q-p)+0)=max 0 (27-p-q-w)+N by omega] at a


theorem road (t : Track r P A B C D M N) : Road r P A B C D M N := by
  induction t with
  | stop h => exact .stop h
  | move h l s t ih => exact .move h s ih

def convex (P : Region) := ∀ A B C D X Y, P A B → P C D →
    (B≤A → D≤C → Y≤X) → P X Y

theorem always : convex everywhere := fun _ _ _ _ _ _ _ _ _ => trivial
theorem topHalf : convex upper := fun _ _ _ _ _ _ g h u => u g h

theorem reprice (t : Track r P A B C D I J) (m : I=M) (n : J=N) : Track r P A B C D M N := by
  rwa [←m,←n]

theorem shorten (g : convex P) (h : P A B) (k : P C D)
    (s : pivot r q A B C D) : Track r P A B C D
       (B+q-D+q+(C+q-A)-27) (max 0 (27-(B+q-D)-q-(C+q-A))) := by
  suffices ∀ d : Nat, ∀ A B C D q : Int, q≤d → P A B → P C D → pivot r q A B C D →
      Track r P A B C D (B+q-D+q+(C+q-A)-27) (max 0 (27-(B+q-D)-q-(C+q-A))) from
    this q.toNat _ _ _ _ _ (by omega) h k s
  intro d
  induction d with
  | zero =>
    intro a b c f t e _ _ u
    have :=u.hq;omega
  | succ d ih =>
    intro a b c f t e l y u
    by_cases w : t<118
    · have v:=Track.move l w u (.stop y)
      rwa [Int.add_zero,Int.add_zero] at v
    obtain ⟨X,Y,i,j,s1,s2,a1,a2,id,o,f1,f2⟩:=cut u (by omega)
    have z:=g _ _ _ _ _ _ l y o
    have v:=chain (ih _ _ _ _ _ (by omega : i≤d) l z f1)
       (ih _ _ _ _ _ (by omega : j≤d) z y f2)
    have :=u.hp;have :=u.hw;have :=f1.hp;have :=f1.hw;have :=f2.hp;have :=f2.hw
    exact reprice v (by omega) (by omega)

theorem compress (g : convex P) (t : Road r P A B C D M N) : Track r P A B C D M N := by
  induction t with
  | stop h => exact .stop h
  | move h s t ih =>
    have :=s.right;have :=s.left
    have u:=chain (shorten g h (ends ih).1 (fixed s)) ih
    exact reprice u (by omega) (by omega)
end E612.Jetty
