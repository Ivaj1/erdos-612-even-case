import Odd.SlabCoherence

/-! Tight frontier tests at maxima of the entire relaxed strip.
The induction is on p+w. If the lexicographically last maximum is
not on the frontier, smaller p+w covers it using the slope bounds. -/
namespace E612.Odd.Cross.Strip.Slab
open Fixed Finset
set_option maxHeartbeats 3200000
variable {a b p q w x z : ℕ} {G : ℕ → ℕ → ℚ}

/-- Fix ties globally in the same order for every tested direction. -/
def Leader (S : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℚ) (x z : ℕ) : Prop :=
  ∀ i j, S i j → F i j ≤ F x z ∧ ((x < i ∨ x=i ∧ z < j) → F i j < F x z)

theorem leader_exists {S : ℕ → ℕ → Prop} (F : ℕ → ℕ → ℚ) {m : ℕ}
    (bounds : ∀ i j, S i j → i < m ∧ j < m) (s : S x z) :
    ∃ i j, S i j ∧ Leader S F i j ∧ F x z ≤ F i j := by
  classical
  let T := ((range m) ×ˢ (range m)).filter fun u => S u.1 u.2
  have mem (i j : ℕ) : (i,j) ∈ T ↔ S i j := by
    simp only [T,mem_filter,mem_product,mem_range]
    exact ⟨And.right,fun h => ⟨bounds i j h,h⟩⟩
  obtain ⟨⟨u,v⟩,h,mx⟩ := T.exists_max_image (fun t => F t.1 t.2) ⟨(x,z),(mem x z).mpr s⟩
  let A := T.filter (fun t => F t.1 t.2=F u v)
  obtain ⟨⟨c,d⟩,cd,xmax⟩ := A.exists_max_image Prod.fst ⟨(u,v),mem_filter.mpr ⟨h,rfl⟩⟩
  let B := A.filter fun t => t.1=c
  obtain ⟨⟨r,t⟩,rt,zmax⟩ := B.exists_max_image Prod.snd ⟨(c,d),mem_filter.mpr ⟨cd,rfl⟩⟩
  obtain ⟨rt,rc⟩ := mem_filter.mp rt
  obtain ⟨sub,e⟩ := mem_filter.mp rt
  change r=c at rc
  change F r t = F u v at e
  have top : ∀ i j, S i j → F i j ≤ F r t := by
    intro i j g
    rw [e]
    exact mx (i,j) ((mem i j).mpr g)
  refine ⟨r,t,(mem r t).mp sub,?_,top _ _ s⟩
  intro k l kl
  refine ⟨top k l kl,?_⟩
  intro later
  by_contra! no
  have win : (k,l) ∈ A :=
    mem_filter.mpr ⟨(mem k l).mpr kl,(le_antisymm (top k l kl) no).trans e⟩
  have le : k≤c := xmax _ win
  have eq : k=c := by omega
  have high : l≤t := zmax (k,l) (mem_filter.mpr ⟨win,eq⟩)
  omega

theorem Leader.peak {S : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℚ} (h : Leader S F x z) :
    Peak S F x z := by
  intro i j k l ij kl _ _ later
  linarith only [(h i j ij).1,(h k l kl).2 later]

/-- A point that meets the individual lower bound already attains
the least value if the previous integer violates a guard. -/
theorem minimal_iff {D : ℕ} (pd : 0<D) (hx : 0<x) (hq : 7≤q) (le : least x z q D ≤ p) :
    p=least x z q D ↔ z+p=q+1 ∨ (p-1)*D<q*x := by
  have h := least_pos x z q D
  constructor
  · intro e
    by_contra! bad
    have big : 1<p := by
      by_contra! l
      have hi := bad.2
      rw [show p-1=0 by omega,zero_mul] at hi
      exact (Nat.not_lt.mpr hi) (Nat.mul_pos (by omega) hx)
    have lb : x*q≤D*(p-1) := by rw [mul_comm x,mul_comm D];exact bad.2
    have := least_le pd (show 0<p-1 by omega) (by omega : q<z+(p-1)) lb
    omega
  rintro (alt|alt)
  · omega
  have u := least_bound pd (le_refl (least x z q D))
  by_contra! bad
  have m := Nat.mul_le_mul_right D (show least x z q D≤p-1 by omega)
  rw [mul_comm (least x z q D)] at m
  omega

def Tight (a b p q w x z : ℕ) : Prop :=
  floorSum q<p+w →
    (z+p=q+1 ∨ (p-1)*den a b x z q<q*x) ∧ (x+w=q+1 ∨ (w-1)*den a b x z q<q*z)

theorem tight_iff (t : Scheduled a b p q w) (s : Slot a b p q w x z) :
    Tight a b p q w x z ↔ Front a b x z q p w := by
  have pm : least x z q (den a b x z q) ≤ p :=
    least_le s.pos t.pp s.lhs (by rw [mul_comm];exact s.left)
  have wm : least z x q (den a b x z q) ≤ w :=
    least_le s.pos t.wp s.rhs (by rw [mul_comm];exact s.right)
  unfold Tight
  rw [← minimal_iff s.pos s.xp t.lo pm,← minimal_iff s.pos s.zp t.lo wm]
  have := t.sum
  constructor
  · intro eq
    refine ⟨s.xp,s.zp,t.lo,t.hi,s.pos,pm,wm,t.pb,t.wb,?_,s.ll,s.rr⟩
    by_cases a : floorSum q<p+w
    · have := eq a
      omega
    omega
  intro f h
  have := f.sum
  omega

structure Leaders (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  bound : ∀ {p q w x z}, Scheduled a b p q w → Slot a b p q w x z →
    Tight a b p q w x z → Leader (Slot a b p q w) (changeAt G p q w) x z →
      Paid G a x (z+p-q) (x+w-q) z p q w

theorem nonfront (h : Smooth G) (t : Scheduled a b p q w)
    (v : Slot a b p q w x z) (bad : ¬ Tight a b p q w x z)
    (ih : ∀ {P W}, P+W<p+w → Front a b x z q P W →
      Paid G a x (z+P-q) (x+W-q) z P q W) :
    Paid G a x (z+p-q) (x+w-q) z p q w := by
  let m := least x z q (den a b x z q)
  let n := least z x q (den a b x z q)
  let total := max (m+n) (floorSum q)
  let P := max m (total-w)
  let W := total-P
  have b₁ : m≤p := least_le v.pos t.pp v.lhs (by rw [Nat.mul_comm];exact v.left)
  have b₂ : n≤w := least_le v.pos t.wp v.rhs (by rw [Nat.mul_comm];exact v.right)
  have st := t.sum
  have cut : m≤P ∧ n≤W ∧ P≤p ∧ W≤w ∧ P+W=total := by unfold W P total;omega
  have lm : q < z+m := (least_pos _ _ _ _).2
  have ln : q < x+n := (least_pos _ _ _ _).2
  have ne : p+w ≠ total := fun k => bad ((tight_iff t v).mpr
    ⟨v.xp,v.zp,t.lo,t.hi,v.pos,b₁,b₂,t.pb,t.wb,k,v.ll,v.rr⟩)
  apply h.lift ⟨v.xp,v.zp⟩ cut.2.2.1 cut.2.2.2.1 (by omega) (by omega)
    (by omega) (by omega)
  have i := v.ll
  have j := v.rr
  unfold lit at i j
  exact ih (by omega) ⟨v.xp,v.zp,t.lo,t.hi,v.pos,cut.1,cut.2.1,(cut.2.2.1.trans t.pb),
    (cut.2.2.2.1.trans t.wb),cut.2.2.2.2,(by unfold lit;omega),(by unfold lit;omega)⟩

theorem funded (ha : 193≤a) (ab : a≤b) (h : Leaders a b G) (n : ℕ) :
    ∀ {p w x z}, p+w=n → Front a b x z q p w →
      Paid G a x (z+p-q) (x+w-q) z p q w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p w x z size f
    by_cases small : cheap a p q w
    · exact Scan.automatic h.toSmooth f small
    obtain ⟨hp,hw,l,r,xb,zb,_⟩ := live f
    have t : Scheduled a b p q w :=
      ⟨f.lo,f.hi,hp,hw,f.pb,f.wb,fun k => ⟨narrow f (ha.trans ab) k,narrow f.reverse (ha.trans ab) k⟩,
        required f,small⟩
    have v : Slot a b p q w x z :=
      ⟨f.xp,f.zp,xb,zb,lower f.reverse ha,upper f.reverse ha,lower f ha,upper f ha,f.pos,
        first_ok f,last_ok f ha,l,r,least_bound f.pos f.pm,least_bound f.pos f.wm,f.ll,f.rr⟩
    obtain ⟨i,j,s,peak,le⟩ := leader_exists (changeAt G p q w)
      (S:=Slot a b p q w) (m:=width b) (fun _ _ u => ⟨u.xb,u.zb⟩) v
    have k : Paid G a i (j+p-q) (i+w-q) j p q w := by
      by_cases yes : Tight a b p q w i j
      · exact h.bound t s yes peak
      exact nonfront h.toSmooth t s yes fun lt fr => ih _ (lt.trans_eq size) rfl fr
    unfold Paid at k ⊢
    unfold changeAt at le
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℚ) a)) le_rfl) k

theorem leaders_iff (ha : 193≤a) (ab : a≤b) : Block a b G ↔ Leaders a b G := by
  refine ⟨fun h => ⟨h.toSmooth,h.size,fun t s _ _ => slot_paid h t s⟩,?_⟩
  intro h
  refine ⟨h.toSmooth,h.size,?_⟩
  intro x z q p w hx hz ql qh pos
  dsimp only
  intro pm wm pb wb sum ll rr
  exact funded ha ab h (p+w) rfl ⟨hx,hz,ql,qh,pos,pm,wm,pb,wb,sum,ll,rr⟩

/-- A stronger or equally good later neighbour certifies a deletion.
The neighbour need not be tight. No ordering of the deletion records is assumed. -/
def Beats (F : ℕ → ℕ → ℚ) (x z i j : ℕ) : Prop :=
  F x z < F i j ∨ (F x z = F i j ∧ (x < i ∨ x=i ∧ z < j))

theorem Leader.excludes {S : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℚ} {i j : ℕ}
    (h : Leader S F x z) (s : S i j) (e : Beats F x z i j) : False := by
  rcases e with k|⟨k,l⟩
  · exact (not_lt.mpr (h i j s).1) k
  exact (h i j s).2 l |>.ne k.symm

theorem Leader.unique {S : ℕ → ℕ → Prop} {F : ℕ → ℕ → ℚ} {i j : ℕ}
    (s : S x z) (h : Leader S F x z) (u : S i j) (k : Leader S F i j) :
    x=i ∧ z=j := by
  have eq := le_antisymm (k x z s).1 (h i j u).1
  have a : ¬(x < i ∨ x=i ∧ z < j) := fun e => h.excludes u (.inr ⟨eq,e⟩)
  have b : ¬(i < x ∨ i=x ∧ j < z) := fun e => k.excludes s (.inr ⟨eq.symm,e⟩)
  omega

structure Cover (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  test : ∀ {p q w x z}, Scheduled a b p q w → Slot a b p q w x z → Tight a b p q w x z →
      Paid G a x (z+p-q) (x+w-q) z p q w ∨
      ∃ i j, Slot a b p q w i j ∧ Beats (changeAt G p q w) x z i j

theorem cover_iff (ha : 193≤a) (ab : a≤b) : Block a b G ↔ Cover a b G := by
  refine ⟨fun h => ⟨h.toSmooth,h.size,fun t s _ => .inl (slot_paid h t s)⟩,?_⟩
  intro h
  apply (leaders_iff ha ab).mpr
  refine ⟨h.toSmooth,h.size,?_⟩
  intro p q w x z t s u k
  rcases h.test t s u with ok|⟨i,j,v,e⟩
  · exact ok
  exact (k.excludes v e).elim

end E612.Odd.Cross.Strip.Slab

namespace E612.Odd.Slab
open Cross.Strip
theorem leader_reduction :
    Pending ↔
      (∀ {r t}, individual r t → Rim.Evidence r t) ∧
      (∀ v ∈ intervals, 196 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Slab.Leaders v.1 v.2 G) := by
  have ordered : ∀ v ∈ intervals, v.1 ≤ v.2 := by
    have e : intervals.all (fun v => decide (v.1≤v.2)) = true := by decide +kernel
    exact fun v h => of_decide_eq_true (List.all_eq_true.mp e v h)
  constructor
  · intro c
    refine ⟨c.c11,?_⟩
    intro v hv l h
    obtain ⟨G,g⟩ := c.grid v hv l h
    exact ⟨G,(Cross.Strip.Slab.leaders_iff (by omega) (ordered v hv)).mp g⟩
  rintro ⟨c,r⟩
  refine ⟨c,?_⟩
  intro v hv l h
  obtain ⟨G,g⟩ := r v hv l h
  exact ⟨G,(Cross.Strip.Slab.leaders_iff (by omega) (ordered v hv)).mpr g⟩

theorem covered_formula {r t d : ℕ} (hr : 2≤r) (ht : 1≤t) (hd : d=t*(3*r-1))
    (small : ∀ {i j}, individual i j → Rim.Evidence i j)
    (cover : ∀ v ∈ intervals, 196 ≤ v.1 → v.1 ≤ 455 → ∃ G, Cross.Strip.Slab.Cover v.1 v.2 G) :
    Eventual r d ↔ Progress.rule r t := by
  apply conditional_eventual hr ht hd
  refine ⟨small,?_⟩
  intro v hv l h
  obtain ⟨G,g⟩ := cover v hv l h
  have e : intervals.all (fun s => decide (s.1 ≤ s.2)) = true := by decide +kernel
  have ab := of_decide_eq_true (List.all_eq_true.mp e v hv)
  exact ⟨G,(Cross.Strip.Slab.cover_iff (by omega) ab).mpr g⟩

end E612.Odd.Slab
