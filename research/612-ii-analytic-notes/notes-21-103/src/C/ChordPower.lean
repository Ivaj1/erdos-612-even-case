import ChordLinear
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}

structure Aff where
  a : Int
  b : Int
def atS (s : Int) (m : Aff) := m.a+s*m.b
def con (k : Int) : Aff := ⟨k,0⟩
instance : Add Aff := ⟨fun m n=>⟨m.a+n.a,m.b+n.b⟩⟩
instance : Sub Aff := ⟨fun m n=>⟨m.a-n.a,m.b-n.b⟩⟩
theorem affAdd (a b : Aff) : atS s (a+b)=atS s a+atS s b := by
  change a.a+b.a+s*(a.b+b.b)=_;unfold atS;grind
theorem affSub (a b : Aff) : atS s (a-b)=atS s a-atS s b := by
  change a.a-b.a+s*(a.b-b.b)=_;unfold atS;grind
theorem affConst (a : Int) : atS s (con a)=a := by simp [atS,con]

abbrev Poly := List Form
def plus : Poly → Poly → Poly
  | [],v => v
  | u,[] => u
  | a::u,b::v => addF a b::plus u v
def stretch (k : Int) (u : Poly) := u.map (multF k)
def sc (a : Aff) (u : Poly) : Poly := plus (stretch a.a u) (constF 0::stretch a.b u)
def ev (r s : Int) (c : List Int) : Poly → Int
  | [] => 0
  | a::u => val r c a+s*ev r s c u

variable {a b : Poly}
theorem evAdd (a b : Poly) : ev r s c (plus a b)=ev r s c a+ev r s c b := by
  induction a generalizing b with
  | nil => simp [plus,ev]
  | cons x u ih =>
    cases b with
    | nil => simp [plus,ev]
    | cons y v => simp only [plus,ev,addVal,ih];grind
theorem evScale (k : Int) (a : Poly) : ev r s c (stretch k a)=k*ev r s c a := by
  induction a with
  | nil => simp [stretch,ev]
  | cons x u ih =>
    rw [show stretch k (x::u)=multF k x::stretch k u by rfl,ev,ev,multVal,ih]
    grind
theorem evSc (v : Aff) (a : Poly) : ev r s c (sc v a)=atS s v*ev r s c a := by
  simp only [sc,evAdd,evScale,ev,constVal,atS];grind

def safe (l : List Int) (K : Int) (a : Poly) : Bool :=
  let x:=a[0]?.getD (constF 0)
  let y:=a[1]?.getD (constF 0)
  let z:=a[2]?.getD (constF 0)
  okayF l x && okayF l (addF (multF 2 x) (multF K y)) &&
    okayF l (addF x (multF K (addF y (multF K z)))) &&
    (a.drop 3).all (okayF l)

theorem cone {K : Int} (sk : 0≤s) (m : s≤K) (k : 0<K)
    (i : 0≤x) (j : 0≤2*x+K*y) (e : 0≤x+K*(y+K*z)) :
    0≤x+s*(y+s*z) := by
  have a := Int.mul_nonneg (Int.mul_nonneg (show 0≤K-s by omega) (show 0≤K-s by omega)) i
  have b := Int.mul_nonneg (Int.mul_nonneg (show 0≤K-s by omega) sk) j
  have c := Int.mul_nonneg (Int.mul_nonneg sk sk) e
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos k k)
  grind

theorem evTop (hr : 500≤r) (hs : 0≤s) (a : Poly)
    (h : a.all (okayF l)=true) : 0≤ev r s (rounds r l) a := by
  induction a with
  | nil => simp [ev]
  | cons x u ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact Int.add_nonneg (positiveF hr h.1) (Int.mul_nonneg hs (ih h.2))

theorem evSafe {K : Int} (hr : 500≤r) (hs : 0≤s) (m : s≤K) (k : 0<K)
    (h : safe l K a=true) : 0≤ev r s (rounds r l) a := by
  let x:=a[0]?.getD (constF 0)
  let y:=a[1]?.getD (constF 0)
  let z:=a[2]?.getD (constF 0)
  let d:=rounds r l
  have e : ev r s d a=val r d x+s*(val r d y+s*(val r d z+s*ev r s d (a.drop 3))) := by
    unfold x y z
    cases a with
    | nil => simp [ev,constVal]
    | cons a b =>
      cases b with
      | nil => simp [ev,constVal]
      | cons b u =>
        cases u with
        | nil => simp [ev,constVal]
        | cons u t => rfl
  simp only [safe,Bool.and_eq_true] at h
  have c := positiveF hr h.1.1.1
  have g := positiveF hr h.1.1.2
  have l1 := positiveF hr h.1.2
  simp only [addVal,multVal] at g l1
  have b := cone hs m k c g l1
  have v := Int.mul_nonneg hs (Int.mul_nonneg hs (Int.mul_nonneg hs (evTop hr hs _ h.2)))
  change 0≤val r d x+s*(val r d y+s*val r d z) at b
  change 0≤ev r s d a
  change 0≤s*(s*(s*ev r s d (a.drop 3))) at v
  rw [e];grind
end E612.Chords
