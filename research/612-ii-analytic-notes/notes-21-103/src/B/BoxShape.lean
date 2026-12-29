import BoxBands
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}

variable {f g F G : Vec}

theorem centeredTotal (r t : Int) (f : Vec) (i n : Nat) :
    total (ax r t f) i n=r*t*n+total f i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]
    unfold ax;omega

theorem realize (s : Pattern n f g) (h : enabled r t f g) : single r t := by
  obtain ⟨⟨bounds,v⟩,e⟩ := h
  have a : per n (ax r t f) := by intro i; unfold ax;rw [s.pf]
  have b : per n (ex t g) := by intro i; unfold ex;rw [s.pg]
  have c : ∀ i, 0<ax r t f i := fun i => (bounds i).1
  have d : ∀ i, 0<ex t g i := v
  have w := (exactRelax s.hn a b c d).mpr (four.mpr e)
  refine ⟨n,ax r t f,ex t g,⟨s.hn,a,b,c,d,?_,w⟩,fun i => (bounds i).2,?_⟩
  · intro i;have := s.tr i;unfold ax ex;grind
  rw [centeredTotal,s.unit];omega

theorem recover (e : single r t) : ∃ n f g, Pattern n f g ∧ enabled r t f g := by
  obtain ⟨n,F,G,h,b,v⟩ := e
  let f := fun i => F i-r*t
  let g := fun i => G i-t
  have i : ax r t f = F := by funext j; unfold ax f;omega
  have j : ex t g = G := by funext j; unfold ex g;omega
  have d := centeredTotal r t f 0 n
  rw [i] at d
  refine ⟨n,f,g,⟨h.hn,?_,?_,?_,by omega⟩,⟨?_,?_⟩,four.mp ?_⟩
  · intro i;unfold f;rw [h.pf]
  · intro i;unfold g;rw [h.pg]
  · intro i;unfold f g;have := h.tr i;grind
  · intro i;unfold f;have := h.hf i;have := b i;omega
  · intro i;unfold g;have := h.hg i;omega
  rw [i,j];exact (exactRelax h.hn h.pf h.pg h.hf h.hg).mp h.cc

theorem criterion (hr : 2≤r) (ht : 1≤t) :
    Large.Counter r t ↔ ∃ n f g, Pattern n f g ∧ enabled r t f g := by
  rw [exactUnit hr ht]
  constructor
  · exact recover
  rintro ⟨n,f,g,s,h⟩; exact realize s h

theorem later (a : RangeOK r t f g) (hr : 2≤r) (hl : t≤l) : RangeOK r l f g := by
  constructor
  · intro i
    obtain ⟨u,v⟩ := a.1 i
    have := Int.mul_nonneg (show 0≤r by omega) (show 0≤l-t by omega)
    have := Int.mul_nonneg (show 0≤5*r-2 by omega) (show 0≤l-t by omega)
    grind
  intro i;have := a.2 i;omega

def fixed (r t : Int) (f g F : Vec) : Prop := RangeOK r t f g ∧ ∀ i, cell r t f g i (F i)

theorem entire (s : Pattern n f g) (hr : 2≤r) (ht : 1≤t) (hl : t≤l) (hu : l≤u)
    (e : fixed r t f g F) (a : fixed r u f g F) : Large.Counter r l := by
  apply (criterion hr (by omega)).mpr
  exact ⟨n,f,g,s,later e.1 hr hl,fun i => ⟨F i,between (e.2 i) (a.2 i) hl hu⟩⟩

theorem lost (s : Pattern n f g) (hr : 2≤r) (ht : 1≤t) (h : enabled r t f g)
    (e : ¬ Large.Counter r (t+1)) :
    ∃ i, (∃ j, cell r t f g i j) ∧ ¬∃ j, cell r (t+1) f g i j := by
  have h1 : ¬∀ i, ∃ j, cell r (t+1) f g i j := by
    intro u;exact e ((criterion hr (by omega)).mpr ⟨n,f,g,s,later h.1 hr (by omega),u⟩)
  obtain ⟨i,a⟩ := Classical.not_forall.mp h1
  exact ⟨i,h.2 i,a⟩
end E612.Boxes
