import AspenShadow
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


def Saw (r j C : Int) (xs : List Strip) :=
  C≤0 ∨ ∃t:Strip,t∈xs ∧ Inside r j t.span ∧ C≤t.height

theorem bandOK {s : Span} (hr : 200≤r) (z : b*r≤h) (d : Inside r j s)
    (u : j<56000*r) (k0 : k=tilt r j) (l0 : l=rise r j) :
    Saw r j (rate r h j) (planks k l b s) := by
  by_cases e : rate r h j≤0
  · exact .inl e
  right
  apply Classical.byContradiction
  intro neg
  have bound : ∀t:Strip,t∈planks k l b s → Inside r j t.span → t.height≤rate r h j-1 := by
    intro t w a;by_cases v : rate r h j≤t.height
    · exact False.elim (neg ⟨_,w,a,v⟩)
    omega
  suffices Good r h j (rate r h j-1) by have :=(least r h j).2 _ this;omega
  refine ⟨by omega,by omega,?_,?_⟩
  · intro v
    have m : b≤110000 := by
      by_cases c : 110000<b
      · have :=Int.mul_lt_mul_of_pos_right c (show 0<r by omega);omega
      omega
    have :=bound ⟨s,300*k-1000⟩ (by unfold planks;simp [m]) d
    simp only at this;rw [←k0];exact this
  intro n Y p q w g
  have t : charge p q w k≤rate r h j-1 := by
    by_cases o : 0<charge p q w k
    · have c:=projected hr g k0 l0 d z
      have m : (project p q w k l b s).left<(project p q w k l b s).right := by
        unfold Inside at c;apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega);omega
      have v : (⟨project p q w k l b s,charge p q w k⟩:Strip)∈dirs.filterMap (pick k l b s) :=
        List.mem_filterMap.mpr ⟨_,listed g,by simp [pick,o,m]⟩
      exact bound ⟨project p q w k l b s,charge p q w k⟩ (by unfold planks;split;exact List.mem_cons_of_mem _ v;exact v) c
    omega
  have q0:=g.sp
  have v:=Int.ediv_mul_le (-need p q w k) (show speed p q w≠0 by omega)
  have x:=Int.mul_le_mul_of_nonneg_left t (show 0≤speed p q w by omega)
  have a : need p q w k≤speed p q w*(rate r h j-1) := by unfold charge at x;grind
  unfold Pay;unfold need at a;rw [←k0];omega

theorem rows (hr : 200≤r) (z : b*r≤h) (u : 0≤j) (v : j<56000*r) :
    Saw r j (rate r h j) (row b) := by
  have s : ∃(k l:Int) (t : Span),Inside r j t ∧ k=(tilt r j:Int) ∧ l=(rise r j:Int) ∧
      (∀w,w∈planks k l b t → w∈row b) := by
    unfold tilt rise row
    by_cases c : j<14000*r
    · refine ⟨13,0,⟨0,14000⟩,by unfold Inside;simp only;omega,by simp [c],by simp [c],?_⟩
      intro w a;simp [a]
    by_cases f : j<28000*r
    · refine ⟨10,420,⟨14000,28000⟩,by unfold Inside;simp only;omega,by simp [c,f],by simp [c,f],?_⟩
      intro w a;simp [a]
    refine ⟨6,1540,⟨28000,56000⟩,by unfold Inside;simp only;omega,by simp [c,f],by simp [c,f],?_⟩
    intro w a;simp [a]
  obtain ⟨k,l,t,c,f,m,y⟩:=s
  rcases bandOK hr z c v f m with p|⟨x,mem,in0,d⟩
  · exact .inl p
  exact .inr ⟨_,y x mem,in0,d⟩

end E612.Aspen
