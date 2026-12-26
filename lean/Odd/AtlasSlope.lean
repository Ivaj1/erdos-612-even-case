import Odd.AtlasGates
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 4800000
variable {s : Params} {p q w n h : ℕ} {a b c : Point} {y : V} {f : T}

def tile (a b c : Point) : T := ⟨node a,node b,node c⟩
def sq : ℚ := 10000000000000000000000

theorem det_pos (h : 0<(tri a b c).d) :
    (tile a b c).pos ∧ ((tri a b c).d:ℚ) = sq*(tile a b c).D := by
  have e : ((tri a b c).d:ℚ)=sq*(tile a b c).D := by
    simp only [tri] at h ⊢
    rw [Nat.cast_sub (by omega)]
    simp only [sq,T.D,turn,tile,node,unit];push_cast;ring
  refine ⟨?_,e⟩
  have u := Nat.cast_pos (α:=ℚ) |>.mpr h
  unfold sq at e
  unfold T.pos;linarith

theorem tilt_eq (h : valid s (tri a b c)=true) :
    ((tri a b c).p:ℚ)=sq*((tile a b c).D+(tile a b c).z) ∧
    ((tri a b c).q:ℚ)=sq*((tile a b c).D+(tile a b c).x-(tile a b c).z) ∧
    ((tri a b c).w:ℚ)=sq*((tile a b c).D-(tile a b c).x) := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hd := h.1.1.1.1.1
  have he := h.1.1.1.1.2
  have e := (det_pos hd).2
  generalize hD : (tri a b c).d = d at e
  simp only [tri] at he hD ⊢
  rw [hD] at he ⊢
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  rw [e]
  simp only [sq,T.x,T.z,tile,node,unit];push_cast
  constructor
  · ring
  constructor <;> ring

def Tilt (s : Params) (y : V) (x z : ℚ) : Prop :=
  ∀ {p q w}, Pass s y p q w → max ((q:ℚ)-s.t) 0 ≤
    s.r*((p:ℚ)+q+w-3*s.t - (x*((w:ℚ)-q)+z*((q:ℚ)-p)))

theorem linear_test (d : f.pos) {t : Tail}
    (hd : (t.d:ℚ)=sq*f.D) (hp : (t.p:ℚ)=sq*(f.D+f.z))
    (hq : (t.q:ℚ)=sq*(f.D+f.x-f.z)) (hw : (t.w:ℚ)=sq*(f.D-f.x))
    (e : test s t p q w) :
    max ((q:ℚ)-s.t) 0 ≤ s.r*((p:ℚ)+q+w-3*s.t -
      ((f.x/f.D)*((w:ℚ)-q)+(f.z/f.D)*((q:ℚ)-p))) := by
  unfold test at e
  have h := (Nat.cast_le (α:=ℚ)).mpr e
  simp only [Nat.cast_add,Nat.cast_mul,nsub] at h
  push_cast at h
  rw [hd,hp,hq,hw] at h
  have l : 0<f.D := d
  field_simp
  unfold sq at h
  linarith only [h]

theorem finite_tilt (m₀ : 6 ≤ minQ s) (h : valid s (tri a b c)=true)
    (ch : rows s a b c (tri a b c) 62 6 n=true)
    (hp : (tile a b c).has y) :
    Tilt s y ((tile a b c).x/(tile a b c).D) ((tile a b c).z/(tile a b c).D) := by
  have hv := h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨d,hd⟩ := det_pos hv.1.1.1.1.1
  obtain ⟨i,j,k⟩ := tilt_eq h
  intro p q w m
  exact linear_test d hd i j k (full_test h ch (feasible m (T.coords d hp)) m.prev (m₀.trans m.mid) m.last)

theorem read_mod (n : ℕ) : unpack (n%(base^3))=unpack n := by
  unfold unpack
  rw [Nat.mod_mod_of_dvd n (by exact dvd_pow_self base (by decide : 3≠0)),
    show base^3=base*(base*base) by ring,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),mul_comm base (base*base),Nat.mod_mul_right_div_self,Nat.mod_mod]

theorem face_eq (n : ℕ) :
    face n = tile (unpack n) (unpack (n/(base^3))) (unpack (n/(base^6))) := by
  simp only [face,vertexOf,A,B,C,read_mod,tile]

end E612.Odd.Cross.Strip.Mesh
