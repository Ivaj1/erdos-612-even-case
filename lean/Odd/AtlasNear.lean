import Odd.AtlasCover
/-! Approach a closed face through regular interior points using only
rational line segments. This also covers boundary vertices. -/
namespace E612.Odd.Cross.Strip.Mesh
open Filter Topology
set_option maxHeartbeats 3200000
variable {fs : List T} {a b p q : V} {f : T} {u : ℚ}

theorem keep_event (a b p q : V) :
    ∀ᶠ u in 𝓝[>] (0:ℚ), keep p (mix p q u) a b := by
  have e : Tendsto (fun u => turn a b (mix p q u)) (𝓝[>] (0:ℚ)) (𝓝 (turn a b p)) := by
    have e : Continuous (fun u => arc (turn a b p) (turn a b q) u) := by unfold arc;fun_prop
    simpa only [turn_mix,arc,sub_zero,one_mul,zero_mul,add_zero] using
      (e.continuousWithinAt (x:=(0:ℚ)) (s:=Set.Ioi 0)).tendsto
  rcases lt_trichotomy 0 (turn a b p) with h|h|h
  · filter_upwards [e.eventually (lt_mem_nhds h)] with u hu
    exact ⟨fun _ => hu,fun v => False.elim (not_lt.mpr h.le v)⟩
  · exact Eventually.of_forall fun _ => ⟨fun h1 => False.elim ((ne_of_lt h1) h),
      fun h1 => False.elim ((ne_of_lt h1) h.symm)⟩
  filter_upwards [e.eventually (gt_mem_nhds h)] with u hu
  exact ⟨fun v => False.elim (not_lt.mpr h.le v),fun _ => hu⟩

def keeps (fs : List T) (p q : V) := ∀ f ∈ fs,
  keep p q f.a f.b ∧ keep p q f.b f.c ∧ keep p q f.c f.a

theorem keep_all (fs : List T) (p q : V) :
    ∀ᶠ u in 𝓝[>] (0:ℚ), keeps fs p (mix p q u) := by
  induction fs with
  | nil => simp [keeps]
  | cons f fs ih =>
    filter_upwards [keep_event f.a f.b p q, keep_event f.b f.c p q,
      keep_event f.c f.a p q,ih] with u A B C D
    intro g hg
    rcases List.mem_cons.mp hg with rfl|e
    · exact ⟨A,B,C⟩
    exact D g e

theorem small (fs : List T) (p q : V) :
    ∃ u, 0<u ∧ u<1 ∧ keeps fs p (mix p q u) :=
  by
    have ep : ∀ᶠ u in 𝓝[>] (0:ℚ), 0<u := self_mem_nhdsWithin
    have el : ∀ᶠ u in 𝓝[>] (0:ℚ), u<1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℚ)<1))
    exact (ep.and (el.and (keep_all fs p q))).exists

theorem keep.off_target (k : keep p (mix p q u) a b) (h : 0<u)
    (t : turn a b q ≠ 0) : turn a b (mix p q u) ≠ 0 := by
  rcases lt_trichotomy 0 (turn a b p) with e|e|e
  · exact (k.1 e).ne'
  · rw [turn_mix,arc,←e,mul_zero,zero_add];exact mul_ne_zero h.ne' t
  exact (k.2 e).ne

theorem keep.off_start (k : keep p q a b) (h : turn a b p ≠ 0) : turn a b q ≠ 0 :=
  h.lt_or_gt.elim (fun v => (k.2 v).ne) (fun v => (k.1 v).ne')

theorem keep.trans {r : V} (k : keep p q a b) (h : keep q r a b) : keep p r a b :=
  ⟨h.1 ∘ k.1,h.2 ∘ k.2⟩

theorem mix_deep (hp : inside p) (hq : deep q) (l : 0<u) (r : u<1) : deep (mix p q u) := by
  simp only [deep,mix,loc,arc]
  have h := (sub_pos.mpr r).le
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg h hp.1) (mul_pos l hq.1),?_,?_⟩
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp.2.1 h) (mul_lt_mul_of_pos_left hq.2.1 l)
  · linarith only [mul_le_mul_of_nonneg_left hp.2.2 h,mul_lt_mul_of_pos_left hq.2.2 l]

def center (f : T) := loc ((f.a.x+f.b.x+f.c.x)/3) ((f.a.z+f.b.z+f.c.z)/3)
theorem core_center (h : f.pos) : f.core (center f) := by
  simp only [T.pos,T.D,T.core,turn,center,loc] at *
  refine ⟨?_,?_,?_⟩ <;> linarith only [h]

theorem make_regular (hs : ∀ f ∈ fs, f.pos) : ∃ q, regular fs q := by
  induction fs with
  | nil => exact ⟨loc 2 1,by norm_num [regular,deep,loc]⟩
  | cons f fs ih =>
    obtain ⟨q,hq⟩ := ih (fun g hg => hs g (by simp [hg]))
    have c := core_center (hs f (by simp))
    have d : ∀ᶠ v in 𝓝[>] (0:ℚ), deep (mix q (center f) v) := by
      have e : Continuous (fun v => arc q.z (center f).z v) := by unfold arc; fun_prop
      have e' : Continuous (fun v => arc q.x (center f).x v) := by unfold arc; fun_prop
      have Z : Tendsto (fun v => arc q.z (center f).z v) (𝓝[>] (0:ℚ)) (𝓝 q.z) := by
        simpa [arc] using (e.continuousWithinAt (x:=(0:ℚ)) (s:=Set.Ioi 0)).tendsto
      have X : Tendsto (fun v => arc q.x (center f).x v) (𝓝[>] (0:ℚ)) (𝓝 q.x) := by
        simpa [arc] using (e'.continuousWithinAt (x:=(0:ℚ)) (s:=Set.Ioi 0)).tendsto
      filter_upwards [Z.eventually (lt_mem_nhds hq.1.1),
        (X.sub Z).eventually (lt_mem_nhds (sub_pos.mpr hq.1.2.1)),
        (X.add Z).eventually (gt_mem_nhds hq.1.2.2)] with t a b c
      exact ⟨a,sub_pos.mp b,c⟩
    have ep : ∀ᶠ v in 𝓝[>] (0:ℚ), 0<v := self_mem_nhdsWithin
    obtain ⟨v,hv,lv,kv⟩ := (d.and (ep.and (keep_all (f::fs) q (center f)))).exists
    refine ⟨_,hv,fun g hg => ?_⟩
    obtain ⟨a,b,c'⟩ := kv g hg
    rcases List.mem_cons.mp hg with rfl|e
    · exact ⟨a.off_target lv c.1.ne',b.off_target lv c.2.1.ne',c'.off_target lv c.2.2.ne'⟩
    obtain ⟨i,j,k⟩ := hq.2 g e
    exact ⟨a.off_start i,b.off_start j,c'.off_start k⟩

theorem Chain.nearby (ch : Chain fs) (hp : inside p) : ∃ q, near fs p q := by
  obtain ⟨q,hq⟩ := make_regular ch.positive
  obtain ⟨u,l,r,k⟩ := small fs p q
  refine ⟨_,⟨mix_deep hp hq.1 l r,fun g hg => ?_⟩,k⟩
  obtain ⟨i,j,m⟩ := hq.2 g hg
  obtain ⟨a,b,c⟩ := k g hg
  exact ⟨a.off_target l i,b.off_target l j,c.off_target l m⟩

def contained (fs : List T) := ∀ f ∈ fs, inside f.a ∧ inside f.b ∧ inside f.c

theorem Chain.approach (ch : Chain fs) (ci : contained fs) (hf : f∈fs) (hp : f.has p) :
    ∃ q, near fs p q ∧ f.core q := by
  have c := core_center (ch.positive f hf)
  obtain ⟨u,l,r,k⟩ := small fs p (center f)
  let t := mix p (center f) u
  have d : f.core t := by
    have m (a b : V) (x : 0≤turn a b p) (y : 0<turn a b (center f)) : 0<turn a b t := by
      unfold t; rw [turn_mix]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr r).le x) (mul_pos l y)
    exact ⟨m _ _ hp.1 c.1,m _ _ hp.2.1 c.2.1,m _ _ hp.2.2 c.2.2⟩
  obtain ⟨A,B,C⟩ := ci f hf
  obtain ⟨q,hq,keepq⟩ := ch.nearby (T.in_bounds (ch.positive f hf) (p:=t)
    ⟨d.1.le,d.2.1.le,d.2.2.le⟩ A B C)
  obtain ⟨a,b,e⟩ := keepq f hf
  refine ⟨q,⟨hq,?_⟩,a.1 d.1,b.1 d.2.1,e.1 d.2.2⟩
  intro g hg
  obtain ⟨a,b,c⟩ := k g hg
  obtain ⟨i,j,m⟩ := keepq g hg
  exact ⟨a.trans i,b.trans j,c.trans m⟩

noncomputable def val (fs : List T) (p : V) : ℚ := by
  classical
  exact if h : ∃ q, near fs p q then price fs p h.choose else 0

theorem Chain.value (ch : Chain fs) (ci : contained fs) (hf : f∈fs) (hp : f.has p) :
    val fs p = f.atP p := by
  obtain ⟨q,e,hq⟩ := ch.approach ci hf hp
  have v : ∃ q, near fs p q := ⟨_,e⟩
  unfold val
  rw [dite_eq_left v,ch.equal v.choose_spec e]
  exact single (ch.count e.1) hf hq (fun a => a.atP p)

theorem Chain.cover (ch : Chain fs) (hp : inside p) : ∃ f∈fs, f.has p := by
  obtain ⟨q,hq,k⟩ := ch.nearby hp
  obtain ⟨f,hf,d⟩ := ch.find hq
  obtain ⟨a,b,c⟩ := k f hf
  exact ⟨f,hf,le_of_not_gt (fun e => not_lt.mpr d.1.le (a.2 e)),
    le_of_not_gt (fun e => not_lt.mpr d.2.1.le (b.2 e)),
    le_of_not_gt (fun e => not_lt.mpr d.2.2.le (c.2 e))⟩
end E612.Odd.Cross.Strip.Mesh
