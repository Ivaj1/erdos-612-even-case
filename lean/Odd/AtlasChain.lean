import Odd.AtlasPlane
import Odd.AtlasEdges
/-! An audited patch gives an identity for every alternating edge function. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
def node (a : Point) : V :=
  ⟨(a.x:ℚ)/unit,(a.z:ℚ)/unit,((a.h:ℚ)-unit)/unit⟩
def vertexOf (k : ℕ) := node (unpack k)
def face (n : ℕ) : T := ⟨vertexOf (A n),vertexOf (B n),vertexOf (C n)⟩
def eval (g : V → V → ℚ) (e : Edge) := g (vertexOf e.1) (vertexOf e.2)
def triSum (g : V → V → ℚ) (f : T) := g f.a f.b + g f.b f.c + g f.c f.a
def Alt (g : V → V → ℚ) := ∀ a b, g b a = -g a b

variable {g : V → V → ℚ} {ns : List ℕ} {bd : List Edge} {e : Edge} {p : V}

theorem revsum (h : Alt g) (es : List Edge) :
    ((es.map Prod.swap).map (eval g)).sum = -(es.map (eval g)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
    change g (vertexOf e.2) (vertexOf e.1) + _ = _
    rw [h];unfold eval;ring

theorem facelist (g : V → V → ℚ) (ns : List ℕ) :
    ((ns.flatMap edges).map (eval g)).sum = ((ns.map face).map (triSum g)).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp [edges,face,eval,triSum,add_assoc]

theorem cancellation (h : closed ns bd=true) (hg : Alt g) :
    ((ns.map face).map (triSum g)).sum = (bd.map (eval g)).sum := by
  let es := ns.flatMap edges ++ bd.map Prod.swap
  have eq : ordering 14 es.length es = ordering 14 es.length (es.map Prod.swap) :=
    beq_iff_eq.mp h
  have perm : List.Perm es (es.map Prod.swap) :=
    (ordering_perm 14 es.length es).symm.trans (eq ▸ ordering_perm 14 es.length (es.map Prod.swap))
  have a := (perm.map (eval g)).sum_eq
  rw [revsum hg] at a
  unfold es at a
  rw [List.map_append,List.sum_append,revsum hg,facelist] at a
  linarith

theorem wall_cases (hw : wall e=true) :
    ((vertexOf e.1).z=0 ∧ (vertexOf e.2).z=0 ∧ (vertexOf e.1).x<(vertexOf e.2).x) ∨
    ((vertexOf e.1).x=(vertexOf e.1).z ∧ (vertexOf e.2).x=(vertexOf e.2).z ∧
      (vertexOf e.2).x<(vertexOf e.1).x) := by
  simp only [wall,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hw
  simp only [vertexOf,node,unit]
  rcases hw with ⟨⟨a,b⟩,h⟩|⟨⟨a,b⟩,h⟩
  · left;rw [a,b];norm_num;exact (div_lt_div_iff_of_pos_right (by norm_num)).mpr (by exact_mod_cast h)
  · right;rw [←a,←b];norm_num;exact (div_lt_div_iff_of_pos_right (by norm_num)).mpr (by exact_mod_cast h)

theorem roof_cases (ht : top e=true) :
    (vertexOf e.1).x=80 ∧ (vertexOf e.1).z=0 ∧
    (vertexOf e.2).x=40 ∧ (vertexOf e.2).z=40 := by
  simp only [top,Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨h,i⟩,j⟩,k⟩ := ht
  simp only [vertexOf,node,h,i,j,k];norm_num [unit]

theorem wall_left (hw : wall e=true) (h : deep p) :
    0 < turn (vertexOf e.1) (vertexOf e.2) p := by
  unfold turn
  rcases wall_cases hw with ⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b];simpa using mul_pos (sub_pos.mpr c) h.1
  · rw [←a,←b]
    linarith only [mul_pos (sub_pos.mpr c) (sub_pos.mpr h.2.1)]

theorem roof_left (ht : top e=true) (h : deep p) :
    0 < turn (vertexOf e.1) (vertexOf e.2) p := by
  obtain ⟨a,b,c,d⟩ := roof_cases ht
  unfold turn;rw [a,b,c,d];linarith only [h.2.2]
end E612.Odd.Cross.Strip.Mesh
