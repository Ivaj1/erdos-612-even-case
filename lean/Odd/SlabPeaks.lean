import Odd.SlabSound

/-! A board-independent reduction. Replace exact frontier equality by
closed affine guards, then keep only strict local maxima relative to
chords through each lattice point. These two steps preserve Block
for every interval with lower endpoint at least 193. -/
namespace E612.Odd.Cross.Strip.Slab
open Fixed Finset
set_option maxHeartbeats 3200000
variable {a b p q w x z : ℕ} {G : ℕ → ℕ → ℚ}

/-- An equality with the average of any opposite pair is enough to
discard this location. Both endpoints must be legal for this same move. -/
def Peak (S : ℕ → ℕ → Prop) (F : ℕ → ℕ → ℚ) (x z : ℕ) : Prop :=
  ∀ i j k l, S i j → S k l → i+k=2*x → j+l=2*z → (x<k ∨ x=k ∧ z<l) →
    F i j + F k l < 2*F x z

theorem peak_exists {S : ℕ → ℕ → Prop} (F : ℕ → ℕ → ℚ) {m : ℕ}
    (bounds : ∀ i j, S i j → i < m ∧ j < m) (s : S x z) :
    ∃ i j, S i j ∧ Peak S F i j ∧ F x z ≤ F i j := by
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
  intro i j k l ij kl _ _ later
  have strict : F k l < F r t := by
    by_contra! no
    have win : (k,l) ∈ A :=
      mem_filter.mpr ⟨(mem k l).mpr kl,(le_antisymm (top k l kl) no).trans e⟩
    have le : k≤c := xmax _ win
    have eq : k=c := by omega
    have high : l≤t := zmax (k,l) (mem_filter.mpr ⟨win,eq⟩)
    omega
  linarith only [top _ _ ij,strict]

/-- Coarse tests depend on the triple only. -/
structure Scheduled (a b p q w : ℕ) : Prop where
  lo : 7≤q
  hi : q≤36
  pp : 0<p
  wp : 0<w
  pb : p≤109
  wb : w≤109
  short : 14≤q → p≤q ∧ w≤q
  sum : floorSum q≤p+w
  hard : ¬ cheap a p q w

/-- For a fixed triple these are linear restrictions on x and z.
The denominator is strictly positive, and both price endpoints are lit. -/
structure Slot (a b p q w x z : ℕ) : Prop where
  xp : 0<x
  zp : 0<z
  xb : x<width b
  zb : z<width b
  xl : first a b w q p ≤ x
  xh : x ≤ last a b w q p
  zl : first a b p q w ≤ z
  zh : z ≤ last a b p q w
  pos : 0<den a b x z q
  dl : firstD a b p q w ≤ den a b x z q
  dh : den a b x z q ≤ lastD a b p q w
  lhs : q<z+p
  rhs : q<x+w
  left : q*x ≤ den a b x z q * p
  right : q*z ≤ den a b x z q * w
  ll : lit b (degree b) x (z+p-q)
  rr : lit b (degree b) z (x+w-q)

def changeAt (G : ℕ → ℕ → ℚ) (p q w x z : ℕ) :=
  G (x+w-q) z - G x (z+p-q)

theorem slot_paid (k : Block a b G) (t : Scheduled a b p q w) (v : Slot a b p q w x z) :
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
  apply k.toSmooth.lift ⟨v.xp,v.zp⟩ cut.2.2.1 cut.2.2.2.1 (by omega) (by omega)
    (by omega) (by omega)
  have i := v.ll
  have j := v.rr
  unfold lit at i j
  exact k.front v.xp v.zp t.lo t.hi v.pos cut.1 cut.2.1 (cut.2.2.1.trans t.pb)
    (cut.2.2.2.1.trans t.wb) cut.2.2.2.2 (by unfold lit;omega) (by unfold lit;omega)

/-- One common price function for the entire family of candidate strips. -/
structure Peaks (a b : ℕ) (G : ℕ → ℕ → ℚ) : Prop extends Smooth G where
  size : ∀ x L, 8*|G x L| ≤ max 0 (reach a (degree a) x L-17)
  bound : ∀ {p q w x z}, Scheduled a b p q w → Slot a b p q w x z →
    Peak (Slot a b p q w) (changeAt G p q w) x z →
      Paid G a x (z+p-q) (x+w-q) z p q w

theorem peaks_iff (ha : 193≤a) (ab : a≤b) : Block a b G ↔ Peaks a b G := by
  refine ⟨fun h => ⟨h.toSmooth,h.size,fun t s _ => slot_paid h t s⟩,?_⟩
  intro h
  refine ⟨h.toSmooth,h.size,?_⟩
  intro x z q p w hx hz ql qh pos
  dsimp only
  intro pm wm pb wb sum ll rr
  have f : Front a b x z q p w := ⟨hx,hz,ql,qh,pos,pm,wm,pb,wb,sum,ll,rr⟩
  by_cases small : cheap a p q w
  · exact Scan.automatic h.toSmooth f small
  obtain ⟨hp,hw,l,r,xb,zb,_⟩ := live f
  have t : Scheduled a b p q w :=
    ⟨ql,qh,hp,hw,pb,wb,fun k => ⟨narrow f (ha.trans ab) k,narrow f.reverse (ha.trans ab) k⟩,
      required f,small⟩
  have v : Slot a b p q w x z :=
    ⟨hx,hz,xb,zb,lower f.reverse ha,upper f.reverse ha,lower f ha,upper f ha,pos,
      first_ok f,last_ok f ha,l,r,least_bound pos pm,least_bound pos wm,ll,rr⟩
  obtain ⟨i,j,s,peak,le⟩ := peak_exists (changeAt G p q w)
    (S:=Slot a b p q w) (m:=width b) (fun _ _ u => ⟨u.xb,u.zb⟩) v
  have k := h.bound t s peak
  unfold Paid at k ⊢
  unfold changeAt at le
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℚ) a)) le_rfl) k
end E612.Odd.Cross.Strip.Slab
