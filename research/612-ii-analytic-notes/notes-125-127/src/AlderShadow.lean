import AlderProject
namespace E612.Alder
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


theorem projected {s : Span} (hr : 250≤r) (g : View r h j n Y p q w)
    (k0 : k=tilt r j) (l0 : l=rise r j) (y : Inside r j s) (z : b*r≤h) :
    Inside r j (project p q w k l b s) := by
  have v : Inside r j ⟨0,56000⟩ := by
    have :=g.low;have :=g.top;unfold Inside;simp only;omega
  have u : Line r j n Y (q-p) (q-2*p) (budget p q w) := g.first
  have w0 : Line r j n Y (-w) (q-2*w) (budget w q p) := g.second
  have e : Line r j n Y 1 2 120000 := by unfold Line;have :=g.sum;omega
  have a : 0<r := by omega
  have nn:=g.pos
  have t : Inside r j (reachX p q w) := by
    have :=keepOK a nn (keepOK a nn v u g.sum g.y0) w0 g.sum g.y0
    exact bothOK a nn (bothOK a nn this u w0) w0 u
  have m : Inside r j ⟨max s.left (reachX p q w).left,min s.right (reachX p q w).right⟩ := by
    unfold Inside at *;simp only;constructor
    · rcases Int.le_total s.left (reachX p q w).left with o|o
      · rw [show max s.left (reachX p q w).left=(reachX p q w).left by omega];omega
      rw [show max s.left (reachX p q w).left=s.left by omega];omega
    rcases Int.le_total s.right (reachX p q w).right with o|o
    · rw [show min s.right (reachX p q w).right=s.right by omega];omega
    rw [show min s.right (reachX p q w).right=(reachX p q w).right by omega];omega
  have j0 : Line r j n Y (-(10+k)) (-50) (10000*l-10*b+1) := by
    have f:=g.bar
    rw [(kink hr j).2.1,←k0,←l0] at f
    have :=Int.mul_le_mul_of_nonneg_left z (show 0≤n by omega)
    have :=Int.mul_le_mul_of_nonneg_left (show 10≤r by omega) (show 0≤n by omega)
    unfold Line;grind
  exact trimOK a nn (trimOK a nn (trimOK a nn m e j0) u j0) w0 j0

theorem listed (g : View r h j n Y p q w) : (⟨p,q,w⟩:Dir)∈dirs := by
  have :=g.steps;have :=g.hp;have :=g.hq;have :=g.hw
  unfold dirs
  refine List.mem_flatMap.mpr ⟨(q-10).toNat,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨(p-1).toNat,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_filterMap.mpr ⟨(w-1).toNat,List.mem_range.mpr (by omega),?_⟩
  have t : eligible p q w = true := by
    have :=g.sp;have :=g.f1;have :=g.f2
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq];omega
  simp only [show ((q-10).toNat:Int)+10=q by omega,show ((p-1).toNat:Int)+1=p by omega,
    show ((w-1).toNat:Int)+1=w by omega,t,↓reduceIte]

end E612.Alder
