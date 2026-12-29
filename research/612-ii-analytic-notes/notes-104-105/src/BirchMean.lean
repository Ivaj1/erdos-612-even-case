import BirchSpan
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}
variable {F : Nat → Nat} {R : Nat → Nat → Prop}

def pot (F : Nat → Nat) (i : Nat) : Nat → Int
  | 0 => 0
  | j+1 => pot F i j + jumpTo F i j

def mass (F : Nat → Nat) (m i : Nat) := pot F (i+1) m-pot F i m

theorem drift (F : Nat → Nat) (i m : Nat) :
    pot F (F i) m=pot F i m+jumpTo F i m-i := by
  induction m with
  | zero => simp [pot,jumpTo]
  | succ m ih => rw [pot,pot,ih,jumpTo];omega

theorem ordered (v : Next n R F) (h : i≤j) (k : Nat) : pot F i k≤pot F j k := by
  induction k with
  | zero => simp [pot]
  | succ k ih => rw [pot,pot];have :=monoJump v h k;omega

theorem wrap (v : Next n R F) (i k : Nat) :
    pot F (i+n) k=pot F i k+k*n := by
  induction k with
  | zero => simp [pot]
  | succ k ih => rw [pot,pot,ih,loopJump v,Int.natCast_add,Int.natCast_add,Int.natCast_one]
                 grind

theorem sumMass (F : Nat → Nat) (m i k : Nat) :
    total (mass F m) i k=pot F (i+k) m-pot F i m := by
  induction k generalizing i with
  | zero => simp [total]
  | succ k ih =>
    rw [total,mass,ih,show i+1+k=i+(k+1) by omega];omega

def Light (v : Next n R F) (m : Nat) := ∀ i, i+n<jumpTo F i m

theorem separate (v : Next n R F) (a : Light v m) :
    per n (mass F m) ∧ (∀ i, 0≤mass F m i) ∧ total (mass F m) 0 n=(m:Int)*n ∧
    ∀ i j, R i j → (n:Int)+1≤total (mass F m) i j := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i;unfold mass;rw [show i+n+1=i+1+n by omega,wrap v,wrap v];omega
  · intro i;unfold mass;have :=ordered v (show i≤i+1 by omega) m;omega
  · rw [sumMass,wrap v];omega
  intro i j h
  have p:=v.first i (i+j) (Or.inr ⟨i,j,by omega,h,rfl⟩)
  have b:=ordered v p m
  rw [drift] at b
  have :=a i;rw [sumMass];omega

inductive Packed (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | empty {i j : Nat} : i≤j → Packed R i j 0
  | step {i j l s m : Nat} : i≤s → R s l → Packed R (s+l) j m → Packed R i j (m+1)

theorem doable (v : Next n R F) (len : ∀ i j, R i j → 1≤j)
    (h : jumpTo F i m≤j) (lim : j≤i+n) : Packed R i j m := by
  have b (k : Nat) : k≤F k := by
    rcases v.attained k with e|⟨s,l,p,g,f⟩
    · omega
    omega
  have hi (u k : Nat) : u≤jumpTo F u k := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [tailJump];exact Nat.le_trans ih (b _)
  induction m generalizing i with
  | zero => exact .empty h
  | succ m ih =>
    rw [jumpTo] at h
    have :=hi (F i) m
    rcases v.attained i with e|⟨s,l,p,g,f⟩
    · omega
    refine .step p g (ih ?_ (by omega))
    rwa [←f]

theorem count (h : Packed R i j m) (p : ∀ s, 0≤a s)
    (f : ∀ s l, R s l → e≤total a s l) :
    i≤j ∧ e*m≤total a i (j-i) := by
  have nn (s k : Nat) : 0≤total a s k := by
    induction k generalizing s with
    | zero => simp [total]
    | succ k ih => rw [total];have :=p s;have :=ih (s+1);omega
  induction h with
  | empty h => simp only [Int.natCast_zero,Int.mul_zero];exact ⟨h,nn _ _⟩
  | @step i j l s m b v h ih =>
    refine ⟨by omega,?_⟩
    rw [show j-i=s-i+(l+(j-(s+l))) by omega,join,show i+(s-i)=s by omega,join,
      Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    have :=nn i (s-i);have :=f s l v;omega
end E612.Birch
