import LaneJoin
namespace E612.Chords
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k h s : Int} {c f l : List Int}

def dot : List Int → List Int → Int
  | a::v,b::w => a*b+dot v w
  | _,_ => 0

def radius : List Int → Int
  | [] => 0
  | a::v => max a (-a)+radius v

def sumV : List Int → List Int → List Int
  | [],b => b
  | a,[] => a
  | a::v,b::w => (a+b)::sumV v w

def scaleV (a : Int) (v : List Int) := v.map (fun b=>a*b)

theorem dotAdd (a b c : List Int) : dot (sumV a b) c = dot a c+dot b c := by
  induction a generalizing b c with
  | nil => simp [dot,sumV]
  | cons x v ih =>
    cases b with
    | nil => simp [dot,sumV]
    | cons y w =>
      cases c with
      | nil => simp [dot,sumV]
      | cons => simp only [dot,sumV,ih,Int.add_mul];omega

theorem dotScale (u : Int) (a b : List Int) : dot (scaleV u a) b=u*dot a b := by
  induction a generalizing b with
  | nil => simp [dot,scaleV]
  | cons x v ih =>
    cases b with
    | nil => simp [dot,scaleV]
    | cons y w => rw [show scaleV u (x::v)=u*x::scaleV u v by rfl,dot,dot,ih];grind

def rounds (r : Int) (v : List Int) : List Int := v.map (fun a=>(r*a+5000)/10000)

theorem error (r : Int) (a c : List Int) :
    r*dot a c-5000*radius a≤10000*dot a (rounds r c) := by
  induction a generalizing c with
  | nil => simp [dot,radius]
  | cons u v ih =>
    cases c with
    | nil =>
      have q:=ih []
      simp [dot,rounds] at q
      simp [dot,rounds,radius];omega
    | cons x w =>
      have z:=ih w
      let y:=(r*x+5000)/10000
      have a : 10000*y-r*x≥ -5000 := by unfold y;omega
      have b : 10000*y-r*x≤5000 := by unfold y;omega
      have h : r*x*u-5000*max u (-u)≤10000*(u*y) := by
        by_cases k : 0≤u
        · have := Int.mul_le_mul_of_nonneg_right a k
          rw [show max u (-u)=u by omega];grind
        have := Int.mul_le_mul_of_nonneg_right b (show 0≤-u by omega)
        rw [show max u (-u)=-u by omega];grind
      rw [show rounds r (x::w)=y::rounds r w by rfl,dot,dot,radius]
      grind

structure Form where
  base : Int
  rank : Int
  vec : List Int

def constF (a : Int) : Form := ⟨a,0,[]⟩
def rankF : Form := ⟨0,1,[]⟩
def basis (i : Nat) : Form := ⟨0,0,List.replicate i 0 ++ [1]⟩
def addF (a b : Form) : Form := ⟨a.base+b.base,a.rank+b.rank,sumV a.vec b.vec⟩
def multF (u : Int) (a : Form) : Form := ⟨u*a.base,u*a.rank,scaleV u a.vec⟩
def val (r : Int) (c : List Int) (a : Form) := a.base+r*a.rank+dot a.vec c
def okayF (l : List Int) (a : Form) : Bool :=
  let m:=10000*a.rank+dot a.vec l
  decide (0≤m) && decide (5000*radius a.vec≤500*m+10000*a.base)

theorem addVal (a b : Form) : val r c (addF a b)=val r c a+val r c b := by
  simp only [val,addF,dotAdd];grind
theorem multVal (u : Int) (a : Form) : val r c (multF u a)=u*val r c a := by
  simp only [val,multF,dotScale];grind
theorem constVal (a : Int) : val r c (constF a)=a := by simp [val,constF,dot]

theorem positiveF (hr : 500≤r) {a : Form} (v : okayF l a=true) :
    0≤val r (rounds r l) a := by
  simp only [okayF,Bool.and_eq_true,decide_eq_true_eq] at v
  have := Int.mul_le_mul_of_nonneg_right hr v.1
  have := error r a.vec l
  unfold val;grind
end E612.Chords
