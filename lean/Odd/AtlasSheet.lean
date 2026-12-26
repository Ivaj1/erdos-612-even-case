import Odd.AtlasBudget
import Odd.AtlasNear
/-! Bind the closed-box, tail, boundary and height checks to the same
encoded faces, including the exterior triangles with zero height. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 560000
def guard (s : Params) (y : V) (x z : ℚ) :=
  Tilt s y x z ∨ (cut s ≤ y.x+y.z ∧ x=0 ∧ z=0)

structure Approved (s : Params) (f : T) : Prop where
  pos : f.pos
  region : inside f.a ∧ inside f.b ∧ inside f.c
  height : ∀ {y : V}, f.has y → f.atP y ≠ 0 → safe s y (f.atP y)
  diag : ∀ {y : V}, f.has y → y.x=y.z → f.atP y=0
  grad : ∀ {y : V}, f.has y → guard s y (f.x/f.D) (f.z/f.D)

structure Sheet (s : Params) (fs : List T) : Prop where
  hs : lim s<80
  ch : Chain fs
  all : ∀ f ∈ fs, Approved s f

variable {s : Params} {fs : List T} {f : T} {n hint : ℕ} {a : Point} {y : V}

theorem certify (hs : profile s) (h : good s n=true) (e : checked s n hint=true) :
    Approved s (face n) := by
  simp only [good,Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,v⟩ := h
  have A := safe_node hs a
  have B := safe_node hs b
  have C := safe_node hs c
  have w := v
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at w
  have d := (det_pos w.1.1.1.1.1).1
  rw [face_eq]
  exact ⟨d,⟨A.dom,B.dom,C.dom⟩,fun {_} hy _ => bary_safe (T.coords d hy) A B C,
    fun {_} hy => bary_diag (T.coords d hy) A B C,fun {_} hy => .inl (finite_tilt (by rcases hs with rfl|rfl|rfl <;> decide) v e hy)⟩

theorem rim_bounds (h : rim s a=true) :
    inside (node a) ∧ (node a).h=0 ∧ cut s≤(node a).x+(node a).z := by
  simp only [rim,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨e,z⟩,d⟩,v⟩ := h
  have Z := (Nat.cast_le (α:=ℚ)).mpr z
  have D := (Nat.cast_le (α:=ℚ)).mpr d
  have k : cut s ≤ if s.t=8 then 23/2 else 66/5 := by unfold cut;split_ifs <;> norm_num
  simp only [inside,node,e,unit] at D ⊢
  push_cast at D ⊢
  refine ⟨⟨by positivity,by linarith,by linarith⟩,by ring,?_⟩
  apply k.trans
  split at v <;> rename_i b
  · have u := (Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true v)
    simp only [unit] at u
    push_cast at u
    rw [ite_eq_left b]
    linarith
  · have u := (Nat.cast_le (α:=ℚ)).mpr (of_decide_eq_true v)
    simp only [unit] at u
    push_cast at u
    rw [ite_eq_right b]
    linarith

theorem certify_pad (h : pad s n=true) : Approved s (face n) := by
  simp only [pad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  obtain ⟨A,ha,u⟩ := rim_bounds a
  obtain ⟨B,hb,v⟩ := rim_bounds b
  obtain ⟨C,hc,w⟩ := rim_bounds c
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

theorem zip_all {ns hints : List ℕ}
    (ht : ns.length=hints.length ∧ (ns.zip hints).all (fun v => checked s v.1 v.2)=true)
    (hn : n∈ns) : ∃ k, checked s n k=true := by
  induction ns generalizing hints with
  | nil => simp at hn
  | cons a ns ih =>
    cases hints with
    | nil => simp at ht
    | cons b hints =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.all_cons,
        Bool.and_eq_true] at ht
      rcases List.mem_cons.mp hn with rfl|e
      · exact ⟨b,ht.2.1⟩
      exact ih ⟨ht.1,ht.2.2⟩ e

theorem certified_sheet {ns hints : List ℕ} {p : Patch}
    (hs : profile s) (hg : ns.all (good s)=true)
    (ht : ns.length=hints.length ∧ (ns.zip hints).all (fun v => checked s v.1 v.2)=true)
    (ha : audit s ns p=true) : Sheet s ((ns++p.extra).map face) := by
  simp only [audit,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨roof,sides⟩,extra⟩,e⟩ := ha
  have approve : ∀ f∈(ns++p.extra).map face, Approved s f := by
    intro f hf
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hn with hn|hn
    · obtain ⟨k,hk⟩ := zip_all ht hn
      exact certify hs (List.all_eq_true.mp hg n hn) hk
    exact certify_pad (List.all_eq_true.mp extra _ hn)
  have r : lim s<80 := by rcases hs with rfl|rfl|rfl <;> norm_num [lim,eight,nine,middle]
  exact ⟨r,⟨fun f hf => (approve f hf).pos,
    ⟨_,_,roof,sides,fun g h => cancellation e h⟩⟩,approve⟩

theorem Sheet.dom (h : Sheet s fs) : contained fs := fun f hf => (h.all f hf).region
theorem Sheet.safe (h : Sheet s fs) (hy : inside y) (e : val fs y ≠ 0) :
    safe s y (val fs y) := by
  obtain ⟨f,hf,v⟩ := h.ch.cover hy
  rw [h.ch.value h.dom hf v] at e ⊢
  exact (h.all f hf).height v e

theorem Sheet.diag (h : Sheet s fs) (hy : inside y) (e : y.x=y.z) : val fs y = 0 := by
  obtain ⟨f,hf,v⟩ := h.ch.cover hy
  rw [h.ch.value h.dom hf v]
  exact (h.all f hf).diag v e

theorem Sheet.zero (h : Sheet s fs) (hy : inside y) (e : 80≤y.x+y.z) : val fs y=0 := by
  by_contra v
  have z := (h.safe hy v).1
  have u := h.hs
  linarith [abs_nonneg (val fs y)]
end E612.Odd.Cross.Strip.Mesh
