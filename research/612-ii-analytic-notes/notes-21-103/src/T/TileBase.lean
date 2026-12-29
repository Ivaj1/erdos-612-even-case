import BoxFill
namespace E612.Fold
open HalfCore (Seq per total around)
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r t d a b c e f u l g : Int} {n m i : Nat}

structure Face where
  a : Int
  b : Int
  c : Int
  e : Int
structure Tile where
  a : Int
  b : Int
  c : Int
  e : Int
  f : Int
def Tile.head (T : Tile) : Face := ⟨T.a,T.b,T.c,T.e⟩
def Tile.last (T : Tile) : Face := ⟨T.b,T.c,T.e,T.f⟩
def Tile.rev (T : Tile) : Tile := ⟨T.f,T.e,T.c,T.b,T.a⟩
def Face.rev (X : Face) : Face := ⟨X.e,X.c,X.b,X.a⟩
def Face.mass (X : Face) := X.a+X.b+X.c+X.e
def rangeW (d a : Int) := 1≤a ∧ a≤2*d
def excess (d a b c : Int) := a+b+c-d
def need (X Y : Face) :=
  max 0 (X.a-Y.a)+max 0 (X.b-Y.b)+max 0 (X.c-Y.c)+max 0 (X.e-Y.e)

structure Local (r d : Int) (T : Tile) : Prop where
  a0 : rangeW d T.a
  b0 : rangeW d T.b
  c0 : rangeW d T.c
  e0 : rangeW d T.e
  f0 : rangeW d T.f
  p : 0<excess d T.a T.b T.c
  q : 0<excess d T.b T.c T.e
  w : 0<excess d T.c T.e T.f
  ok : ∃ k, Boxes.Forms r T.b T.c T.e
      (excess d T.a T.b T.c) (excess d T.b T.c T.e) (excess d T.c T.e T.f) k

variable {X Y Z : Face} {T V : Tile}

theorem triangle (X Y Z : Face) : need X Z≤need X Y+need Y Z := by
  have step (a b c : Int) : max 0 (a-c)≤max 0 (a-b)+max 0 (b-c) := by omega
  have := step X.a Y.a Z.a;have := step X.b Y.b Z.b
  have := step X.c Y.c Z.c;have := step X.e Y.e Z.e
  unfold need;omega

theorem mirror (v : Local r d T) : Local r d T.rev := by
  obtain ⟨k,h⟩ := v.ok
  have s (a b c : Int) : excess d c b a=excess d a b c := by unfold excess;omega
  refine ⟨v.f0,v.e0,v.c0,v.b0,v.a0,?_,?_,?_,k,?_⟩
  · exact (s T.c T.e T.f).symm ▸ v.w
  · exact (s T.b T.c T.e).symm ▸ v.q
  · exact (s T.a T.b T.c).symm ▸ v.p
  simp only [Tile.rev]
  rw [s T.c T.e T.f,s T.b T.c T.e,s T.a T.b T.c]
  refine ⟨h.pos,h.cap,h.base,h.right,h.left,?_⟩
  rw [Int.add_comm (excess d T.c T.e T.f), Int.add_right_comm T.c T.e T.b]
  exact h.both

theorem larger (h : Local r d T) (a0 : T.a≤V.a) (b0 : T.b≤V.b) (c0 : T.c≤V.c)
    (e0 : T.e≤V.e) (f0 : T.f≤V.f) (a1 : V.a≤2*d) (b1 : V.b≤2*d) (c1 : V.c≤2*d)
    (e1 : V.e≤2*d) (f1 : V.f≤2*d) : Local r d V := by
  obtain ⟨k,v⟩ := h.ok
  have p := h.p;have q := h.q; have w := h.w
  have := h.a0.1;have := h.b0.1;have := h.c0.1;have := h.e0.1;have := h.f0.1
  refine ⟨⟨by omega,a1⟩,⟨by omega,b1⟩,⟨by omega,c1⟩,⟨by omega,e1⟩,⟨by omega,f1⟩,
    ?_,?_,?_,k,Boxes.dominate v b0 c0 e0 ?_ ?_ ?_⟩ <;> unfold excess at * <;> omega

def window (a : Seq) (i : Nat) : Tile := ⟨a i,a (i+1),a (i+2),a (i+3),a (i+4)⟩

theorem actual {v w : Seq} (h : Boxes.Good r d n v w) (bound : ∀ i, v i≤2*d) (i : Nat) :
    Local r d (window v i) := by
  have s (i : Nat) : excess d (v i) (v (i+1)) (v (i+2))=w (i+1) := by
    have := h.tr i;unfold excess;omega
  obtain ⟨k,o⟩ := (Boxes.exactRelax h.hn h.pf h.pg h.hf h.hg).mp h.cc (i+1)
  have l := s (i+1);have z := s (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at o l z
  have g (i : Nat) : rangeW d (v i) := ⟨h.hf i,bound i⟩
  refine ⟨g _,g _,g _,g _,g _,?_,?_,?_,k,?_⟩ <;> simp only [window,s i,l,z]
  · exact h.hg _
  · exact h.hg _
  · exact h.hg _
  · exact o

theorem recover {v : Seq} (hn : 0<n) (hv : per n v)
    (e : ∀ i, Local r d (window v i)) :
    Boxes.Good r d n v (Boxes.rise n d v) := by
  let w:= Boxes.rise n d v
  obtain ⟨hw,h⟩ := Boxes.create hn hv d
  have eq (i : Nat) : excess d (v i) (v (i+1)) (v (i+2))=w (i+1) := by
    have := h i;unfold excess w;omega
  have vw (i : Nat) : 0<w (i+1) ∧ ∃ k, Boxes.Forms r (v (i+1)) (v (i+2)) (v (i+3))
      (w (i+1)) (w (i+2)) (w (i+3)) k := by
    have p := (e i).p; have l := (e i).ok
    have f := eq (i+1); have g := eq (i+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at f g
    simp only [window,eq i,f,g] at p l
    exact ⟨p,l⟩
  have hg (i : Nat) : 0<w i := by
    have q := (vw (i+n-1)).1
    rwa [show i+n-1+1=i+n by omega,show w (i+n)=w i from hw i] at q
  have hf (i : Nat) : 0<v i := (e i).a0.1
  refine ⟨hn,hv,hw,hf,hg,h,(Boxes.exactRelax hn hv hw hf hg).mpr ?_⟩
  intro i
  have q := (vw (i+n-1)).2
  change ∃ k, Boxes.Forms r (v i) (v (i+1)) (v (i+2)) (w i) (w (i+1)) (w (i+2)) k
  have p : per n w := hw
  rwa [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,show i+n-1+3=i+2+n by omega,
    hv i,hv (i+1),hv (i+2),p i,p (i+1),p (i+2)] at q
end E612.Fold
