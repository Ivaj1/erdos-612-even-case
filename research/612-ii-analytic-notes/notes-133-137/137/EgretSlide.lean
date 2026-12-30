import EgretRoof
namespace E612.Egret
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}

theorem funds (s : Gate r L x y z R p q w) (i : 1≤m) (em : m=p+q+w-21) :
    0≤r*m+7-q ∧ 20*(r-2)*reach r R z ≤ 20*(r-2)*reach r x L+440*(r*m+7-q) ∧
    ((q=9 ∧ w=1 ∧ m=1) ∨
      22*(r-3)*reach r R z ≤ 22*(r-3)*reach r x L+440*(r*m+7-q)) := by
  have a:=rawLevels s;unfold rank at a
  have :=s.hp;have :=s.hw;have :=s.hr
  have h : reach r R z = reach r x L+2*(p-w) := by
    have :=s.lo; have :=s.hi; unfold reach;omega
  have hc :=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤m by omega)
  have b : 0≤16*m+7-q ∧ p-w≤11*m ∧ 14*(p-w)≤11*(16*m+7-q) := by omega
  have h1:=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤11*m-(p-w) by omega)
  rw [h]
  refine ⟨by grind,by grind,?_⟩
  by_cases exc : q=9 ∧ w=1 ∧ m=1
  · exact .inl exc
  have d : p-w≤10*m ∧ 13*(p-w)≤10*(16*m+7-q) := by omega
  have h2:=Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤10*m-(p-w) by omega)
  right;grind

theorem slide (s : Gate r L x y z R p q w) (i : 1≤p+q+w-21) :
    0≤r*(p+q+w-21)+7-q ∧ roof r R z ≤ roof r x L+440*(r*(p+q+w-21)+7-q) := by
  obtain ⟨b,c,d⟩:=funds s i rfl
  refine ⟨b,?_⟩
  rcases d with ⟨a,e,f⟩|g
  · have k:=(special s (by omega) (.inl a) (by omega)).2 a
    have t:=Int.mul_nonneg (show 0≤r-13 by have :=s.hr;omega)
      (show 0≤3*r-40-2*reach r R z by unfold reach;omega)
    have l : 22*(r-3)*reach r R z-(r-13)*(3*r-40)≤20*(r-2)*reach r R z := by grind
    unfold roof;omega
  · unfold roof;omega

end E612.Egret
