import AshEnds
namespace E612.Ash
open Large HalfCore
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

open Quoin (fee cat)
inductive Net (r t : Int) : Pt → Pt → Pt → Pt → List Int → Prop where
| one {A X Y B : Pt} : Check r t A X Y → Check r t X Y B →
    Net r t A X Y B [X.u+Y.u-2*t]
| more {A X Y B V W E : Pt} {s : List Int} : Check r t A X Y → Check r t X Y B →
    Check r t Y B V → Net r t B V W E s → Net r t A X W E ((X.u+Y.u-2*t)::s)

variable {s e : List Int} {F G : Pt}

theorem neq (a : Net r t A X Y B s) : s≠[] := by cases a <;> simp

theorem front (a : Net r t A X Y B s) : ∃ Z, Check r t A X Z := by
  cases a with
  | one h _ => exact ⟨_,h⟩
  | more h _ _ _ => exact ⟨_,h⟩

theorem rear (a : Net r t A X Y B s) : ∃ Z, Check r t Z Y B := by
  induction a with
  | one _ h => exact ⟨_,h⟩
  | more _ _ _ _ ih => exact ih

theorem floor (a : Net r t A X Y B s) : ∀ v∈s, 2-2*t≤v := by
  induction a with
  | one h g =>
    have :=h.1.2.2.1;have :=g.1.2.2.1
    simp only [List.mem_singleton];intro v p;omega
  | more h g _ _ ih =>
    have :=h.1.2.2.1;have :=g.1.2.2.1
    intro v p
    rcases List.mem_cons.mp p with l|l
    · omega
    · exact ih _ l

theorem atom (a : Check r t A X Y) (b : Check r t X Y B) :
    toll r t A [X,Y] B=X.u+Y.u-2*t := by
  have :=a.2.1;have :=b.2.1
  simp [toll,fee]
  grind

theorem add (r t : Int) (A B F : Pt) (xs ys : List Pt) :
    toll r t A (xs++B::ys) F=toll r t A xs B+toll r t B ys F := by
  unfold toll;rw [cat];simp only [fee,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
  grind

theorem scan (a : Net r t A X Y B s) :
    ∃ xs : List Pt, xs.length+1=3*s.length ∧ Scan r t A X xs Y B ∧ toll r t A xs B=s.sum := by
  induction a with
  | @one A X Y B h g =>
    exact ⟨[X,Y],rfl,⟨rfl,Y,h,rfl,B,g,rfl,rfl⟩,by simp [atom h g]⟩
  | @more A X Y B V W E s h g p _ ih =>
    obtain ⟨l,d,f,e⟩:=ih
    refine ⟨[X,Y]++B::l,by simp;omega,⟨rfl,Y,h,rfl,B,g,rfl,V,p,f⟩,?_⟩
    rw [add,atom h g,e,List.sum_cons]

theorem extract (a : Scan r t A X xs Y B) (l : xs.length+1=3*n) :
    ∃ s : List Int, Net r t A X Y B s ∧ s.length=n ∧ s.sum=toll r t A xs B := by
  induction n generalizing A X xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp at l;omega
    | cons _ xs =>
      rw [Scan] at a
      obtain ⟨rfl,Z,h,f⟩:=a
      cases xs with
      | nil => simp at l;omega
      | cons _ xs =>
        rw [Scan] at f
        obtain ⟨rfl,U,g,k⟩:=f
        cases xs with
        | nil =>
          rw [Scan] at k
          obtain ⟨rfl,rfl⟩:=k
          exact ⟨_,.one h g,by simp at *;omega,by simp [atom h g]⟩
        | cons _ ys =>
          rw [Scan] at k
          obtain ⟨rfl,V,p,j⟩:=k
          obtain ⟨s,a,b,c⟩:=ih j (by simp at l;omega)
          refine ⟨_,.more h g p a,by simp [b],?_⟩
          change _=toll r t A ([X,Z]++U::ys) B
          rw [add,List.sum_cons,atom h g,c]

theorem split (a : Net r t A X Y B (s++e)) (l : s≠[]) (v : e≠[]) :
    ∃ P Q R, Net r t A X P Q s ∧ Check r t P Q R ∧ Net r t Q R Y B e := by
  induction s generalizing A X with
  | nil => contradiction
  | cons i s ih =>
    rw [List.cons_append] at a
    generalize eq : i :: (s ++ e) = w at a
    cases a with
    | one h g => simp [v] at eq
    | more h g k j =>
      simp only [List.cons.injEq] at eq
      rw [eq.1];rw [←eq.2] at j
      by_cases u : s=[]
      · subst s;exact ⟨_,_,_,.one h g,k,j⟩
      obtain ⟨P,Q,R,a,b,c⟩:=ih j u
      exact ⟨P,Q,R,.more h g k a,b,c⟩
end E612.Ash
