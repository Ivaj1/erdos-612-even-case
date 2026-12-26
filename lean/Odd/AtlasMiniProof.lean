import Odd.AtlasRange
import Odd.AtlasSheet
namespace E612.Odd.Cross.Strip.Mesh
open Short
set_option maxHeartbeats 960000
variable {s : Params} {a b c : Point} {f : T} {y : V} {n hint : ℕ}

theorem tiny_node (hs : Small s) (v : compactVertex s a=true) : NodeOK s (node a) := by
  let m := (a.h-unit)+(unit-a.h)
  have ex : |(node a).h| ≤ (m:ℚ)/unit := by
    have e1 : (a.h:ℚ)≤(m:ℚ)+unit := by exact_mod_cast (show a.h≤ m+unit by unfold m;omega)
    have e2 : (unit:ℚ)≤(m:ℚ)+a.h := by exact_mod_cast (show unit≤ m+a.h by unfold m;omega)
    simp only [node,unit] at e1 e2 ⊢
    push_cast at e1 e2 ⊢
    rw [abs_le]
    constructor <;> linarith
  simp only [compactVertex,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at v
  obtain ⟨⟨d,k⟩,v⟩ := v
  have dz : (node a).z≤(node a).x := by
    exact (div_le_div_iff_of_pos_right (by norm_num [unit] : (0:ℚ)<unit)).mpr (by exact_mod_cast d)
  have z : 0≤(node a).z := by simp only [node,unit];positivity
  have a0 : (node a).x=(node a).z → (node a).h=0 := by
    intro e
    have eq : a.z=a.x := by
      have u := (div_left_inj₀ (show (unit:ℚ)≠0 by norm_num [unit])).mp e.symm
      exact_mod_cast u
    have m0 : a.h=unit := by simp [eq] at k;omega
    simp [node,m0]
  have u : (100:ℚ)*(a.x+a.z+8*(m:ℚ))≤(height s:ℚ)*unit := by
    exact_mod_cast (show 100*(a.x+a.z+8*m)≤height s*unit from v)
  have same : lim s=(height s:ℚ)/100 ∧ lim' s=(height s:ℚ)/100 ∧ lim s<80 := by
    rcases hs with rfl|rfl|rfl <;> norm_num [lim,lim',height,six,seven,oct]
  have C : safe s (node a) (node a).h := by
    simp only [safe,same.1,same.2.1,node,unit] at ex z u dz ⊢
    push_cast at ex z u dz ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith
  have r : (node a).x+(node a).z<80 := by linarith only [same.2.2,C.1,abs_nonneg (node a).h]
  exact ⟨⟨z,dz,r.le⟩,r,a0,C⟩

theorem tiny_tilt (_hs : Small s) (v : valid s (tri a b c)=true)
    (vp : test s (tri a b c) s.stop (minQ s) 1) (vw : test s (tri a b c) 1 (minQ s) s.stop)
    (ch : rows s a b c (tri a b c) 62 (minQ s) n=true)
    (hp : (tile a b c).has y) :
    Tilt s y ((tile a b c).x/(tile a b c).D) ((tile a b c).z/(tile a b c).D) := by
  have hv := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨d,hd⟩ := det_pos hv.1.1.1.1.1
  obtain ⟨i,j,k⟩ := tilt_eq v
  intro p q w m
  apply linear_test d hd i j k
  have u := hv.1.1.1.2
  by_cases P : s.stop≤p
  · exact higher u vp P m.mid m.last
  by_cases W : s.stop≤w
  · exact higher u vw m.prev m.mid W
  by_cases Q : s.stop≤q
  · exact higher u hv.1.2 m.prev Q m.last
  exact rows_sound u (feasible m (T.coords d hp)) m.prev m.last
    (not_le.mp P) (not_le.mp Q) (not_le.mp W) _ m.mid ch

theorem tiny_cell (hs : Small s) (h : compact s n hint=true) : Approved s (face n) := by
  simp only [compact,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,v⟩,vp⟩,vw⟩,ch⟩ := h
  have A := tiny_node hs a
  have B := tiny_node hs b
  have C := tiny_node hs c
  have w := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at w
  have d := (det_pos w.1.1.1.1.1).1
  rw [face_eq]
  exact ⟨d,⟨A.dom,B.dom,C.dom⟩,fun {_} hy _ => bary_safe (T.coords d hy) A B C,
    fun {_} hy => bary_diag (T.coords d hy) A B C,fun {_} hy => .inl (tiny_tilt hs v vp vw ch hy)⟩

theorem fringe_bounds (hs : Small s) (h : fringe s a=true) :
    inside (node a) ∧ (node a).h=0 ∧ cut s≤(node a).x+(node a).z := by
  simp only [fringe,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨e,z⟩,d⟩,v⟩ := h
  have Z := (Nat.cast_le (α:=ℚ)).mpr z
  have D := (Nat.cast_le (α:=ℚ)).mpr d
  simp only [inside,node,e,unit] at D ⊢
  push_cast at D ⊢
  refine ⟨⟨by positivity,by linarith,by linarith⟩,by ring,?_⟩
  have u := (Nat.cast_le (α:=ℚ)).mpr v
  rcases hs with rfl|rfl|rfl <;> norm_num [cut,six,seven,oct,unit] at u ⊢ <;> linarith

theorem tiny_pad (hs : Small s) (h : extraCheck s n=true) : Approved s (face n) := by
  simp only [extraCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  obtain ⟨A,ha,u⟩ := fringe_bounds hs a
  obtain ⟨B,hb,v⟩ := fringe_bounds hs b
  obtain ⟨C,hc,w⟩ := fringe_bounds hs c
  have t := (det_pos d).1
  have e (y : V) : (face n).atP y=0 := by
    simp [T.atP,face,vertexOf,ha,hb,hc]
  refine ⟨t,⟨A,B,C⟩,fun {y} _ h => False.elim (h (e y)),fun {y} _ _ => e y,?_⟩
  intro y m
  have k := T.coords (f:=face n) t m
  right
  refine ⟨?_,by simp [face,T.x,vertexOf,ha,hb,hc],by simp [face,T.z,vertexOf,ha,hb,hc]⟩
  change cut s ≤ (face n).a.x+(face n).a.z at u
  change cut s ≤ (face n).b.x+(face n).b.z at v
  change cut s ≤ (face n).c.x+(face n).c.z at w
  linarith only [mul_le_mul_of_nonneg_left u k.a,mul_le_mul_of_nonneg_left v k.b,
    mul_le_mul_of_nonneg_left w k.c,k.X,k.Z,congrArg (fun x => x*cut s) k.sum]

theorem tiny_sheet {ns : List (ℕ × ℕ)} {p : Patch}
    (hs : Small s) (ht : ns.all (fun v => compact s v.1 v.2)=true)
    (ha : miniAudit s (ns.map Prod.fst) p=true) :
    Sheet s ((ns.map Prod.fst++p.extra).map face) := by
  simp only [miniAudit,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨roof,sides⟩,extra⟩,e⟩ := ha
  have approve : ∀ f∈(ns.map Prod.fst++p.extra).map face, Approved s f := by
    intro f hf
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hn with hn|hn
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
      exact tiny_cell (hint:=i.2) hs (List.all_eq_true.mp ht i hi)
    exact tiny_pad hs (List.all_eq_true.mp extra _ hn)
  have r : lim s<80 := by rcases hs with rfl|rfl|rfl <;> norm_num [lim,height,six,seven,oct]
  exact ⟨r,⟨fun f hf => (approve f hf).pos,
    ⟨_,_,roof,sides,fun g h => cancellation e h⟩⟩,approve⟩
end E612.Odd.Cross.Strip.Mesh
