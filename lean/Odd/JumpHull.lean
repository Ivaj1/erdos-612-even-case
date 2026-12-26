import Odd.Eventual
import Odd.JumpFrame

/-! A common piecewise affine price over an entire rank interval.
Fix just the source and target price pieces. The excesses can vary.
The inequalities are affine on the projection to rank and three
translated widths. They need only be proved at exposed corners of
the finite projection. There is no assumption of connected fibres,
continuity across seams, or density of integer points in a relaxation. -/
namespace E612.Odd.Jump
open Port Finset
set_option maxHeartbeats 2800000

abbrev Point := ℕ × ℕ × ℕ × ℕ
structure Form where
  c : ℝ
  k : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

def Form.atPt (f : Form) (s : Point) : ℝ :=
  f.c+f.k*s.1+f.u*s.2.1+f.v*s.2.2.1+f.w*s.2.2.2

def dot (s : Point) : Form := ⟨0,s.1,s.2.1,s.2.2.1,s.2.2.2⟩

/-- A supporting linear functional, with ties broken by another linear
functional. Both are restricted to the projection of an actual cell. -/
def Corner (S : Point → Prop) (x : Point) : Prop :=
  S x ∧ ∃ f g : Form, ∀ y, S y → y≠x →
    f.atPt y < f.atPt x ∨ (f.atPt y = f.atPt x ∧ g.atPt y < g.atPt x)

theorem dot_strict {x y : Point} (ne : y≠x)
    (h : (dot y).atPt y ≤ (dot x).atPt x) : (dot x).atPt y < (dot x).atPt x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨i,j,k,l⟩
  have e : (a:ℝ)≠i ∨ (b:ℝ)≠j ∨ (c:ℝ)≠k ∨ (d:ℝ)≠l := by
    simpa only [Nat.cast_inj,ne_eq] using
      (show a≠i ∨ b≠j ∨ c≠k ∨ d≠l by
        by_contra! no
        exact ne (by simp [no.1,no.2.1,no.2.2.1,no.2.2.2]))
  have pos : 0 < ((a:ℝ)-i)^2 + ((b:ℝ)-j)^2 + ((c:ℝ)-k)^2 + ((d:ℝ)-l)^2 := by
    rcases e with e|e|e|e <;>
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr e),sq_nonneg ((a:ℝ)-i),
        sq_nonneg ((b:ℝ)-j),sq_nonneg ((c:ℝ)-k),sq_nonneg ((d:ℝ)-l)]
  simp only [dot,Form.atPt] at h ⊢
  linarith only [h,pos]

theorem support {S : Point → Prop} {x : Point} {b : Finset Point} (f : Form)
    (bounded : ∀ y, S y → y∈b) (sx : S x) :
    ∃ z, Corner S z ∧ f.atPt x ≤ f.atPt z := by
  classical
  let A := b.filter S
  have mem (s) : s∈A ↔ S s :=
    ⟨fun k => (mem_filter.mp k).2,fun k => mem_filter.mpr ⟨bounded _ k,k⟩⟩
  obtain ⟨y,hy,my⟩ := A.exists_max_image f.atPt ⟨x,(mem _).mpr sx⟩
  let B := A.filter fun s => f.atPt s = f.atPt y
  obtain ⟨z,hz,mz⟩ := B.exists_max_image (fun s => (dot s).atPt s) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  obtain ⟨za,ze⟩ := mem_filter.mp hz
  refine ⟨z,⟨(mem _).mp za,f,dot z,?_⟩,ze.symm ▸ my _ ((mem _).mpr sx)⟩
  intro i si ne
  have ia := (mem _).mpr si
  rcases (my _ ia).lt_or_eq with e|e
  · exact .inl (e.trans_eq ze.symm)
  exact .inr ⟨e.trans ze.symm,dot_strict ne (mz i (mem_filter.mpr ⟨ia,e⟩))⟩

/-- Labels may be shared between any ranks and any letters. The
unrestricted labelling gives the converse of the reduction. -/
abbrev Label := ℕ × Letter × Letter
structure Plane where
  c : ℝ
  k : ℝ
  u : ℝ
  v : ℝ
structure Model where
  label : ℕ → Letter → Letter → Label
  plane : Label → Plane

def Model.value (M : Model) (r : ℕ) (a b : Letter) : ℝ :=
  let f := M.plane (M.label r a b)
  f.c+f.k*r+f.u*a.1+f.v*b.1

def gap (H t : ℕ) (i j : Plane) : Form :=
  ⟨i.c+(↑(H*t) : ℝ)-j.c,i.k-j.k,i.u,i.v-j.u-1,-j.v⟩

variable {L H r t : ℕ} {M : Model} {i j : Label}

def Cell (M : Model) (L H t : ℕ) (i j : Label) (s : Point) : Prop :=
  ∃ a b c : Letter, L≤ s.1 ∧ Port.Active H s.1 t a b c ∧
    M.label s.1 a b=i ∧ M.label s.1 b c=j ∧ s.2=(a.1,b.1,c.1)

def Vertices (M : Model) (L H t : ℕ) :=
  ∀ i j x, Corner (Cell M L H t i j) x →
    (gap H t (M.plane i) (M.plane j)).atPt x ≤ 0

def box (H t : ℕ) : Finset Point :=
  let s := range (7*(H*t)+1)
  range (H+1) ×ˢ (s ×ˢ (s ×ˢ s))

theorem bounded (lo : 2≤L) (s : Point) (h : Cell M L H t i j s) : s∈box H t := by
  rcases s with ⟨r,x⟩
  obtain ⟨a,b,c,lr,⟨rh,xp,yp,zp,o⟩,_,_,e⟩ := h
  dsimp only at lr rh xp yp zp o e
  subst x
  obtain ⟨_,ax,_,by',_,cz,_⟩ := (frame_iff (lo.trans lr)).mpr o
  have up : t*(3*r-1) ≤ 3*(H*t) :=
    (Nat.mul_le_mul_left t (show 3*r-1 ≤ 3*H by omega)).trans_eq (by ring)
  have vv := Nat.mul_le_mul_right t (show H-r≤H by omega)
  simp only [box,mem_product,mem_range]
  omega

theorem gap_eq (M : Model) (r H t : ℕ) (a b c : Letter) :
    (gap H t (M.plane (M.label r a b)) (M.plane (M.label r b c))).atPt
      (r,a.1,b.1,c.1) ≤ 0 ↔ Port.Pays H t (M.value r) a b c := by
  simp only [gap,Form.atPt,Port.Pays,Model.value]
  constructor <;> intro h <;> linarith only [h]

theorem vertices_iff (lo : 2≤L) :
    Vertices M L H t ↔ ∀ r, L≤r → r≤H → Port.Good H r t (M.value r) := by
  constructor
  · intro check r l _ a b c ok
    let i := M.label r a b
    let j := M.label r b c
    have base : Cell M L H t i j (r,a.1,b.1,c.1) := ⟨a,b,c,l,ok,rfl,rfl,rfl⟩
    obtain ⟨y,h,k⟩ := support (gap H t (M.plane i) (M.plane j)) (bounded lo) base
    exact (gap_eq _ _ _ _ _ _ _).mp (k.trans (check i j y h))
  rintro p i j ⟨r,x⟩ ⟨⟨a,b,c,l,o,hi,hj,e⟩,_⟩
  dsimp only at e hi hj l o
  subst x i j
  exact (gap_eq _ _ _ _ _ _ _).mpr (p r l o.1 a b c o)

theorem vertices_all (lo : 2≤L) (ht : 0<t) :
    (∃ M, Vertices M L H t) ↔ ∀ r, L≤r → r≤H → Eventual r (t*(3*r-1)) := by
  classical
  constructor
  · rintro ⟨M,h⟩ r l u
    have hr := lo.trans l
    exact (eventual_iff hr).mpr (Port.sufficient hr ht rfl u (M.value r) ((vertices_iff lo).mp h r l u))
  intro yes
  have p (r : ℕ) : ∃ P, L≤r → r≤H → Port.Good H r t P := by
    by_cases h : L≤r ∧ r≤H
    · obtain ⟨P,k⟩ := (price_iff_all (lo.trans h.1) ht rfl h.2).mp
        ((eventual_iff (lo.trans h.1)).mp (yes r h.1 h.2))
      exact ⟨P,fun _ _ => k⟩
    exact ⟨fun _ _ => 0,fun l u => (h ⟨l,u⟩).elim⟩
  choose P g using p
  let M : Model := ⟨fun r a b => (r,a,b),fun i => ⟨P i.1 i.2.1 i.2.2,0,0,0⟩⟩
  refine ⟨M,(vertices_iff lo).mpr ?_⟩
  intro r l u
  have eq : M.value r = P r := by funext a b;simp [M,Model.value]
  rw [eq]
  exact g r l u

end E612.Odd.Jump
