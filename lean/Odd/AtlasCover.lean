import Odd.AtlasWinding
import Odd.AtlasChain
/-! Compute the area multiplicity by a horizontal ray. Then compare two
nearby regular points by a ray on their common line. The change in winding
is supported on edges through the original point. Multiplying by the
interpolated edge height there proves agreement even at vertices. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
def total (fs : List T) (g : T → ℚ) := (fs.map g).sum
def hit (p : V) (f : T) : ℚ := if f.core p then 1 else 0
def regular (fs : List T) (p : V) := deep p ∧ ∀ f ∈ fs, off f p

structure Chain (fs : List T) : Prop where
  positive : ∀ f ∈ fs, f.pos
  border : ∃ bd roof, top roof=true ∧ bd.all wall=true ∧
    ∀ g, Alt g → total fs (triSum g) = ((roof::bd).map (eval g)).sum

variable {fs : List T} {bd : List Edge} {e : Edge} {p q r : V} {f : T}
theorem sum_same {α : Type} {s : List α} {g : α → ℚ} (h : ∀ a ∈ s, g a=0) :
    (s.map g).sum=0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,h a (by simp),zero_add,ih]
    exact fun b hb => h b (by simp [hb])

theorem total_congr {f g : T → ℚ} (h : ∀ a ∈ fs, f a=g a) : total fs f=total fs g :=
  congrArg List.sum (List.map_congr_left h)

theorem ray_wall (h : wall e=true) (hp : deep p) :
    eval (wind (ray p 0 1) p) e=0 := by
  have d := wall_left h hp
  simp only [eval,wind,jump,rise,ray,zero_mul,one_mul,zero_add,d,neg_pos,not_lt.mpr d.le,
    and_false,ite_false,sub_zero,and_true]
  split
  next v =>
    rcases wall_cases h with ⟨a,b,c⟩|⟨a,b,c⟩ <;> linarith [v.1,v.2]
  rfl

theorem ray_roof (h : top e=true) (hp : deep p) :
    eval (wind (ray p 0 1) p) e=1 := by
  have d := roof_left h hp
  obtain ⟨a,b,c,k⟩ := roof_cases h
  have u : (vertexOf e.1).z-p.z≤0 := by linarith [hp.1]
  have v : 0<(vertexOf e.2).z-p.z := by linarith [hp.2.1,hp.2.2]
  simp [eval,wind,jump,rise,ray,u,v,d,not_lt.mpr d.le]

theorem Chain.count (ch : Chain fs) (hp : regular fs p) : total fs (hit p) = 1 := by
  obtain ⟨bd,e,he,hb,h⟩ := ch.border
  have alt : Alt (wind (ray p 0 1) p) := wind_flip _ _
  rw [← total_congr (g:=hit p) (f:=triSum (wind (ray p 0 1) p)) (fun a ha =>
    count_one (ch.positive a ha) (hp.2 a ha) (.inr one_ne_zero)),h _ alt,
    List.map_cons,List.sum_cons,ray_roof he hp.1, sum_same (fun i hi =>
    ray_wall (List.all_eq_true.mp hb i hi) hp.1),add_zero]

theorem Chain.find (ch : Chain fs) (hp : regular fs p) : ∃ f ∈ fs, f.core p := by
  by_contra! h
  have u : total fs (hit p) = 0 := sum_same (fun i hi => by simp [hit,h i hi])
  linarith [ch.count hp]

theorem total_zero (h : total fs (hit p)=0) (g : T → ℚ) :
    (∀ a ∈ fs, ¬a.core p) ∧ total fs (fun i => hit p i*g i)=0 := by
  induction fs with
  | nil => simp [total]
  | cons a fs ih =>
    have u : 0 ≤ total fs (hit p) := by
      apply List.sum_nonneg
      intro i hi
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
      unfold hit;split <;> norm_num
    change hit p a+total fs (hit p)=0 at h
    by_cases v : a.core p
    · rw [show hit p a=1 by simp [hit,v]] at h;linarith
    rw [show hit p a=0 by simp [hit,v],zero_add] at h
    have r := ih h
    refine ⟨by simp [v];exact r.1,?_⟩
    change hit p a*g a+total fs _=0
    rw [show hit p a=0 by simp [hit,v],zero_mul,zero_add,r.2]

theorem single (h : total fs (hit p)=1) (hf : f ∈ fs) (hp : f.core p) (g : T → ℚ) :
    total fs (fun i => hit p i*g i) = g f := by
  induction fs with
  | nil => simp at hf
  | cons a fs ih =>
    change hit p a+total fs (hit p)=1 at h
    change hit p a*g a+total fs _=_
    by_cases v : a.core p
    · rw [show hit p a=1 by simp [hit,v]] at h ⊢
      have z := total_zero (p:=p) (fs:=fs) (by linarith) g
      rcases List.mem_cons.mp hf with rfl|e
      · rw [z.2];ring
      exact False.elim (z.1 f e hp)
    rw [show hit p a=0 by simp [hit,v]] at h ⊢
    rw [zero_add] at h
    rw [zero_mul,zero_add]
    exact ih h ((List.mem_cons.mp hf).resolve_left (by rintro rfl;exact v hp))

def keep (p q a b : V) :=
  (0 < turn a b p → 0 < turn a b q) ∧ (turn a b p < 0 → turn a b q < 0)
def near (fs : List T) (p q : V) := regular fs q ∧ ∀ f ∈ fs,
  keep p q f.a f.b ∧ keep p q f.b f.c ∧ keep p q f.c f.a
def diff (p q r : V) (h : V → ℚ) (a b : V) :=
  (wind h q a b - wind h r a b)*T.sideValue a b p

theorem diff_alt (p q r : V) (h : V → ℚ) : Alt (diff p q r h) := by
  intro a b
  unfold diff
  rw [wind_flip h q a b,wind_flip h r a b]
  by_cases e : a.x≠b.x ∨ a.z≠b.z
  · rw [T.side_symm a b p e];ring
  push Not at e
  have hx : ∀ t, wind h t a b=0 := by
    intro t; simp [wind,jump,rise,turn,e.1,e.2]
  simp [hx]

theorem diff_side (h : V → ℚ) (hf : f.pos)
    (u : keep p q f.a f.b) (v : keep p r f.a f.b) :
    diff p q r h f.a f.b = (wind h q f.a f.b-wind h r f.a f.b)*f.atP p := by
  unfold diff
  rcases lt_trichotomy 0 (turn f.a f.b p) with e|e|e
  · rw [wind_same h (u.1 e) (v.1 e)];ring
  · rw [T.side_eq hf e.symm]
  · have l : 0<turn f.b f.a q := by rw [flip_side];exact neg_pos.mpr (u.2 e)
    have m : 0<turn f.b f.a r := by rw [flip_side];exact neg_pos.mpr (v.2 e)
    have w := wind_same h l m
    rw [wind_flip h q f.a f.b,wind_flip h r f.a f.b,neg_inj] at w
    rw [w];ring

theorem diffs (h : V → ℚ) (hf : f.pos)
    (u : keep p q f.a f.b ∧ keep p q f.b f.c ∧ keep p q f.c f.a)
    (v : keep p r f.a f.b ∧ keep p r f.b f.c ∧ keep p r f.c f.a) :
    triSum (diff p q r h) f =
      (triSum (wind h q) f - triSum (wind h r) f)*f.atP p := by
  have h1 : f.rot.pos := by unfold T.pos;rw [T.rotD];exact hf
  have h2 : f.rot.rot.pos := by unfold T.pos;rw [T.rotD];exact h1
  have a := diff_side h hf u.1 v.1
  have b := diff_side h h1 u.2.1 v.2.1
  have c := diff_side h h2 u.2.2 v.2.2
  simp only [T.rotP] at b c
  simp only [T.rot] at b c
  unfold triSum;rw [a,b,c];ring

theorem totals_sub (f g : T → ℚ) (s : List T) :
    (s.map (fun a => f a - g a)).sum=(s.map f).sum-(s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons,List.sum_cons,ih];ring

def price (fs : List T) (p q : V) := total fs (fun f => hit q f*f.atP p)

theorem Chain.equal (ch : Chain fs) (u : near fs p q) (v : near fs p r) :
    price fs p q = price fs p r := by
  by_cases e : q.x=r.x ∧ q.z=r.z
  · apply total_congr;intro f _
    by_cases a : f.core q
    · have b : f.core r := by simpa only [T.core,turn,e.1,e.2] using a
      simp [hit,a,b]
    have b : ¬f.core r := by simpa only [T.core,turn,e.1,e.2] using a
    simp [hit,a,b]
  let x := q.z-r.z
  let z := r.x-q.x
  have nz : x≠0 ∨ z≠0 := by
    unfold x z;by_contra! h
    exact e ⟨(sub_eq_zero.mp h.2).symm,sub_eq_zero.mp h.1⟩
  have eq : ray q x z = ray r x z := by
    funext a;unfold ray x z;ring
  obtain ⟨bd,i,hi,hb,border⟩ := ch.border
  have zero := border _ (diff_alt p q r (ray q x z))
  rw [sum_same] at zero
  · have t : total fs (fun f => hit q f*f.atP p - hit r f*f.atP p) = 0 := by
      rw [←zero]
      apply total_congr
      intro f hf
      rw [diffs _ (ch.positive f hf) (u.2 f hf) (v.2 f hf),sub_mul]
      have hq : triSum (wind (ray q x z) q) f = hit q f :=
        count_one (ch.positive f hf) (u.1.2 f hf) nz
      have hr : triSum (wind (ray r x z) r) f = hit r f :=
        count_one (ch.positive f hf) (v.1.2 f hf) nz
      rw [hq,eq,hr]
    unfold price total
    unfold total at t
    rw [totals_sub (fun f => hit q f*f.atP p) (fun f => hit r f*f.atP p)] at t
    exact sub_eq_zero.mp t
  intro j hj
  have L (s : V) (hs : deep s) : 0 < turn (vertexOf j.1) (vertexOf j.2) s := by
    rcases List.mem_cons.mp hj with rfl|g
    · exact roof_left hi hs
    exact wall_left (List.all_eq_true.mp hb _ g) hs
  unfold eval diff
  rw [wind_same _ (L q u.1.1) (L r v.1.1),sub_self,zero_mul]
end E612.Odd.Cross.Strip.Mesh
