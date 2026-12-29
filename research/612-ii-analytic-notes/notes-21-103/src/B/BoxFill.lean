import BoxGrow
import LargeCounter
namespace E612.Boxes
open HalfCore
set_option maxHeartbeats 3800000
set_option linter.unusedVariables false
variable {r d x y z p q w k m t l j u v a b c : Int} {n : Nat}


variable {f g F : HalfCore.Seq} {T U : Int}

theorem totalCap (f : HalfCore.Seq) (h : ∀ i, f i≤U) (i n : Nat) : total f i n≤U*n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Int.natCast_succ,Int.mul_add,Int.mul_one]
    have := h i; have := ih (i+1);omega

theorem fill (f : HalfCore.Seq) (i n : Nat) (h : ∀ i, f i≤U) (a : total f i n≤T) (b : T≤U*n) :
    ∃ F : HalfCore.Seq, (∀ j, f j≤F j ∧ F j≤U) ∧ total F i n=T := by
  induction n generalizing i T with
  | zero =>
    simp [total] at a b
    exact ⟨f,fun j => ⟨by omega,h j⟩,by simp [total];omega⟩
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one] at b
    rw [total] at a
    let X := max (f i) (T-U*n)
    have l := totalCap f h (i+1) n
    obtain ⟨F,m,e⟩ := ih (T:=T-X) (i+1) (by unfold X;omega) (by unfold X;omega)
    let G := fun j => if j=i then X else F j
    have rest (p q : Nat) (d : i<p) : total G p q=total F p q := by
      induction q generalizing p with
      | zero => rfl
      | succ q ih =>
        rw [total,total,ih (p+1) (by omega)]
        simp [G,show p≠i by omega]
    refine ⟨G,?_,?_⟩
    · intro j
      by_cases e : j=i
      · subst j; simp only [G,ite_true];have := h i;unfold X;omega
      simpa [G,e] using m j
    rw [total,rest (i+1) n (by omega),e]
    simp only [G,ite_true];omega

theorem extend (n : Nat) (f : HalfCore.Seq) (i j : Nat) (e : i+j≤n) :
    total (fun l => f (l%n)) i j = total f i j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [total,total,ih (i+1) (by omega)]
    simp [Nat.mod_eq_of_lt (show i<n by omega)]

theorem modValue (pf : per n f) (i : Nat) : f (i%n)=f i := by
  have v := periodMul pf (i%n) (i/n)
  rw [Nat.mod_add_div] at v
  exact v.symm

theorem inflate (a : Good r d n f g) (cap : ∀ i, f i≤U) (lo : total f 0 n≤T) (hi : T≤U*n) :
    ∃ F G, Good r d n F G ∧ (∀ i, f i≤F i ∧ F i≤U) ∧ total F 0 n=T := by
  obtain ⟨F,v,e⟩ := fill f 0 n cap lo hi
  let b := fun i => F (i%n)
  have s (i : Nat) : f i≤b i ∧ b i≤U := by
    have c := v (i%n)
    rw [modValue a.pf] at c;exact c
  have p : per n b := by intro i;simp [b,Nat.add_mod_right]
  exact ⟨b,_,greater a p (fun i => (s i).1) (Int.le_refl d),s,
    (extend n F 0 n (by omega)).trans e⟩

def single (r t : Int) :=
  ∃ n f g, Good r (t*(3*r-1)) n f g ∧ (∀ i, f i≤2*(t*(3*r-1))) ∧ total f 0 n=r*t*n-1

theorem exactUnit (hr : 2≤r) (ht : 1≤t) : Large.Counter r t ↔ single r t := by
  constructor
  · rintro ⟨n,f,g,p,pf,pg,c,d,e,v,b⟩
    have h : Good r (t*(3*r-1)) n f g := ⟨p,pf,pg,fun i => (c i).1,d,e,v⟩
    rw [Int.mul_comm t r] at b
    have z := Int.mul_nonneg (show 0≤5*r-2 by omega) (show 0≤t by omega)
    have i : r*t≤2*(t*(3*r-1)) := by grind
    have j := Int.mul_le_mul_of_nonneg_right i (show (0:Int)≤n by omega)
    obtain ⟨F,G,s,u,l⟩ := inflate (T:=r*t*n-1) h (fun i => (c i).2) (by omega) (by omega)
    exact ⟨n,F,G,s,fun i => (u i).2,l⟩
  rintro ⟨n,f,g,h,b,e⟩
  exact ⟨n,f,g,h.hn,h.pf,h.pg,fun i => ⟨h.hf i,b i⟩,h.hg,h.tr,h.cc,by rw [Int.mul_comm t r];omega⟩
end E612.Boxes
