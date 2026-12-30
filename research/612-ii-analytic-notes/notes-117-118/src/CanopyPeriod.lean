import CanopyCount
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {a u : HalfCore.Seq}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem noMarks (g0 : Track r w (chart r a))
    (pa : per n a) (h : ∀ i, (w i).a=a i)
    (v : ¬ ∃ i, hit r w i) : 0≤income r a n := by
  have hr:=g0.hr;have u0:=rates hr
  have t (i : Nat) : tick r w i=1 := by
    have z (j : Nat) : (w j).a>r-6:= Int.lt_of_not_ge (fun e=>v ⟨j,e⟩)
    unfold tick
    split
    · rfl
    have :=z (i+1);have :=z (i+2);have :=z (i+3);have :=z (i+4);omega
  have b (i : Nat) : bal r w (chart r a) 0≤bal r w (chart r a) i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [flow g0,t]
      have :=Int.mul_le_mul_of_nonneg_left (g0.good (i+1)).2.2.1 (show 0≤weight r by omega)
      have z : rate r≤weight r:=by unfold rate weight;omega
      grind
  have z:=b (0+n*1)
  unfold bal at z
  rw [chartLaps pa,h,h,h,h] at z
  simp only [Nat.mul_one,Nat.zero_add,Int.natCast_one,Int.one_mul] at z
  rw [show n+1=1+n by omega,pa,show a n=a 0 by simpa using pa 0] at z
  omega

theorem sumValue (g0 : Track r w (chart r a))
    (pa : per n a) (h : ∀ i, (w i).a=a i) : 0≤income r a n := by
  by_cases v : ∃ i, hit r w i
  · obtain ⟨m,g⟩:=v
    have f : ∃ i, hit r w i ∧ ¬hit r w (i+1) := by
      by_cases k : hit r w (m+1)
      · exact ⟨m+1,k,markApart g0 g k⟩
      exact ⟨m,g,k⟩
    obtain ⟨i,x,y⟩:=f
    let e:=chart r a i + value r (w i).a (w (i+1)).a
    let b:=min e (chart r a (i+2) + weight r*(r-6+1))
    have s : ready r w (chart r a) b i:=⟨Int.min_le_left _ _,fun _=>Int.min_le_right _ _⟩
    let k:=(e-b+1).toNat
    have x0 : mark w (r-6) (i+n*k):= by
      unfold mark;rw [h,periodMul pa,←h];exact x
    have y0 : ¬mark w (r-6) (i+n*k+1):= by
      unfold mark;rw [show i+n*k+1=i+1+n*k by omega,h,periodMul pa,←h];exact y
    obtain ⟨z,o⟩:=splitAll (chart r a) 0 0 0 (by omega) x x0 y0
    have j:=journey g0 o s
    unfold passes at j
    rw [chartLaps pa,show i+n*k+1=i+1+n*k by omega,h,h,periodMul pa,periodMul pa,←h,←h] at j
    have y1 : b≤e+k*income r a n:=by unfold e;omega
    by_cases w0 : income r a n<0
    · have :=Int.mul_le_mul_of_nonneg_left (show income r a n≤ -1 by omega)
        (show 0≤(k:Int) by omega)
      have : e-b+1≤(k:Int):=by unfold k;omega
      grind
    omega
  exact noMarks g0 pa h v
end E612.Canopy
