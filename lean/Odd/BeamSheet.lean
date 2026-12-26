import Odd.BeamCheck
import Odd.AtlasWalk

/-! A rank-dependent budget follows the same faces as the slope proof.
This makes the width of the exterior collar an independent parameter. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam
set_option maxHeartbeats 2400000
def Spec.U (s : Spec) : ℚ := (s.sumMax:ℚ)/unit
def Spec.W (s : Spec) : ℚ := (s.sideMax:ℚ)/(2*unit)
structure Fit (s : Spec) : Prop where
  under : s.U ≤ lim s.cfg
  side : s.W ≤ lim' s.cfg
  top : lim s.cfg < 80
  six : 6 ≤ minQ s.cfg

def Price (s : Spec) (a : V) (v : ℚ) :=
  8*|v| ≤ s.U-a.x-a.z ∧ 8*|v| ≤ s.W-a.x-a.z/2 ∧ 8*|v| ≤ s.W-a.x/2-a.z

variable {s : Spec} {a : Point} {f : T} {y : V} {n hint : ℕ} {fs : List T}

theorem Price.safe (v : Price s y y.h) (h : Fit s) : safe s.cfg y y.h :=
  ⟨by linarith [v.1,h.under], by linarith [v.2.1,h.side],by linarith [v.2.2,h.side]⟩

theorem node_test (h : Fit s) (v : vertexOK s a=true) :
    NodeOK s.cfg (node a) ∧ Price s (node a) (node a).h := by
  let m := (a.h-unit)+(unit-a.h)
  have ex : |(node a).h| ≤ (m:ℚ)/unit := by
    have e1 : (a.h:ℚ)≤(m:ℚ)+unit := by exact_mod_cast (show a.h≤ m+unit by unfold m;omega)
    have e2 : (unit:ℚ)≤(m:ℚ)+a.h := by exact_mod_cast (show unit≤ m+a.h by unfold m;omega)
    simp only [node,unit] at e1 e2 ⊢
    push_cast at e1 e2 ⊢
    rw [abs_le]
    constructor <;> linarith
  simp only [vertexOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at v
  obtain ⟨⟨⟨d,k⟩,u⟩,v⟩ := v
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

  have cap : Price s (node a) (node a).h := by
    have u' := (Nat.cast_le (α:=ℚ)).mpr u
    have v' := (Nat.cast_le (α:=ℚ)).mpr v
    simp only [Price, Spec.U, Spec.W, node,unit] at ex dz ⊢
    change ((8*m+a.x+a.z:ℕ):ℚ)≤ s.sumMax at u'
    change ((16*m+2*a.x+a.z:ℕ):ℚ)≤ s.sideMax at v'
    push_cast at ex dz u' v' ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith only [u',v',dz,ex]
  have r : (node a).x+(node a).z<80 := by linarith only [h.under,h.top,cap.1,abs_nonneg (node a).h]
  exact ⟨⟨⟨z,dz,r.le⟩,r,a0,cap.safe h⟩,cap⟩

theorem bary_price (r : f.Bary y) (a : Price s f.a f.a.h) (b : Price s f.b f.b.h) (c : Price s f.c f.c.h) :
    Price s y (f.atP y) := by
  have u := abs_bary r
  have l := congrArg (fun x => x*s.U) r.sum
  have k := congrArg (fun x => x*s.W) r.sum
  refine ⟨?_,?_,?_⟩
  · linarith only [r.X,r.Z,u,l,mul_le_mul_of_nonneg_left a.1 r.a,
      mul_le_mul_of_nonneg_left b.1 r.b,mul_le_mul_of_nonneg_left c.1 r.c]
  · linarith only [r.X,r.Z,u,k,mul_le_mul_of_nonneg_left a.2.1 r.a,
      mul_le_mul_of_nonneg_left b.2.1 r.b,mul_le_mul_of_nonneg_left c.2.1 r.c]
  · linarith only [r.X,r.Z,u,k,mul_le_mul_of_nonneg_left a.2.2 r.a,
      mul_le_mul_of_nonneg_left b.2.2 r.b,mul_le_mul_of_nonneg_left c.2.2 r.c]

def Strong (s : Spec) (f : T) := ∀ {y : V}, f.has y → f.atP y ≠ 0 → Price s y (f.atP y)

theorem cell (hs : Fit s) (h : check s n hint=true) :
    Approved s.cfg (face n) ∧ Strong s (face n) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,v⟩,e⟩ := h
  obtain ⟨A,a'⟩ := node_test hs a
  obtain ⟨B,b'⟩ := node_test hs b
  obtain ⟨C,c'⟩ := node_test hs c
  have w := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at w
  have d := (det_pos w.1.1.1.1.1).1
  rw [face_eq]
  exact ⟨⟨d,⟨A.dom,B.dom,C.dom⟩,fun {_} hy _ => bary_safe (T.coords d hy) A B C,
    fun {_} hy => bary_diag (T.coords d hy) A B C,fun {_} hy => .inl (finite_tilt hs.six v e hy)⟩,
    fun {_} hy _ => bary_price (T.coords d hy) a' b' c'⟩

theorem pad_zero (h : pad s.cfg n=true) : Strong s (face n) := by
  simp only [pad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,_⟩ := h
  have ha := (rim_bounds a).2.1
  have hb := (rim_bounds b).2.1
  have hc := (rim_bounds c).2.1
  intro y _ e
  exact False.elim (e (by simp [T.atP,face,vertexOf,ha,hb,hc]))

structure Surface (s : Spec) (fs : List T) : Prop where
  sheet : Sheet s.cfg fs
  all : ∀ f ∈ fs, Strong s f

theorem certify {ns : List (ℕ × ℕ)} {p : Patch}
    (hs : Fit s) (hg : ns.all (fun v => check s v.1 v.2)=true)
    (ha : audit s.cfg (ns.map Prod.fst) p=true) :
    Surface s (((ns.map Prod.fst)++p.extra).map face) := by
  simp only [audit,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨roof,sides⟩,extra⟩,e⟩ := ha
  have approve : ∀ f∈((ns.map Prod.fst)++p.extra).map face, Approved s.cfg f ∧ Strong s f := by
    intro f hf
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hn with hn|hn
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
      exact cell hs (List.all_eq_true.mp hg x hx)
    have h := List.all_eq_true.mp extra _ hn
    exact ⟨certify_pad h,pad_zero h⟩
  exact ⟨⟨hs.top,⟨fun f hf => (approve f hf).1.pos,
    ⟨_,_,roof,sides,fun g h => cancellation e h⟩⟩,fun f hf => (approve f hf).1⟩,
    fun f hf => (approve f hf).2⟩

theorem Surface.localPrice (h : Surface s fs) (hy : inside y) (e : val fs y ≠ 0) :
    Price s y (val fs y) := by
  obtain ⟨f,hf,v⟩ := h.sheet.ch.cover hy
  rw [h.sheet.ch.value h.sheet.dom hf v] at e ⊢
  exact h.all f hf v e

variable {x z : ℚ}
theorem Surface.budget (h : Surface s fs) (hx : 0≤x) (hz : 0≤z) (e : pot fs x z≠0) :
    Price s (loc x z) (pot fs x z) := by
  by_cases u : x+z≤80
  · rcases le_total z x with k|k
    · have d : inside (loc x z) := ⟨hz,k,u⟩
      have rel : pot fs x z = val fs (loc x z) := h.sheet.direct d
      rw [rel] at e ⊢
      exact h.localPrice d e
    · have d : inside (pair (loc x z)) := ⟨hx,k,by simp only [pair,loc];linarith⟩
      have rel : pot fs x z = -val fs (pair (loc x z)) := h.sheet.reverse d
      rw [rel] at e ⊢
      have v := h.localPrice d (neg_ne_zero.mp e)
      simp only [Price,pair,loc,abs_neg] at v ⊢
      exact ⟨by linarith [v.1],by linarith [v.2.2],by linarith [v.2.1]⟩
  exact False.elim (e (h.sheet.outer (p:=loc x z) ⟨hx,hz⟩ (not_le.mp u).le))

end E612.Odd.Cross.Strip.Mesh.Beam
