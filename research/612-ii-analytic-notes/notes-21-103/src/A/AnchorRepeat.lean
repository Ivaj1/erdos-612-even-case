import BoxParity
namespace E612.Anchor
open Large Boxes Seat
set_option maxHeartbeats 4300000
set_option linter.unusedVariables false
variable {r t d n₀ e m u z x y p h j : Int} {f g : Boxes.Vec} {k n i : Nat} {X Y Z A B : Pt}

open HalfCore (per periodMul total laps)

def raised (n : Nat) (d : Int) (f : Vec) : Vec :=
  fun i => if i%n<4 then 2*d else f i

theorem cost (hn : 4≤n) (hd : 0<d) (lo : ∀ i, 0<f i) (hi : ∀ i, f i≤2*d) :
    total (raised n d f) 0 n ≤ total f 0 n+8*d := by
  have q (i j : Nat) (a : 4≤i) (b : i+j≤n) :
      total (raised n d f) i j=total f i j := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [total,total,ih (i+1) (by omega) (by omega)]
      simp [raised,Nat.mod_eq_of_lt (show i<n by omega),show ¬i<4 by omega]
  have a := HalfCore.join (raised n d f) 0 4 (n-4)
  have b := HalfCore.join f 0 4 (n-4)
  rw [show 4+(n-4)=n by omega,q _ (n-4) (by omega) (by omega)] at a
  rw [show 4+(n-4)=n by omega] at b
  have t : total (raised n d f) 0 4≤2*d*4 :=
    totalCap _ (U:=2*d) (fun i => by
      unfold raised;split
      · omega
      have := hi i;omega) 0 4
  have v : 0≤total f 0 4 := by
    have := lo 0;have := lo 1;have := lo 2;have := lo 3
    simp only [total,Nat.reduceAdd];omega
  omega

theorem prepare (s : Setup r t p h j) (c : Counter r t) (M : Int) :
    ∃ n F G, Boxes.Good r (t*(3*r-1)) n F G ∧ (∀ i, F i≤2*(t*(3*r-1))) ∧
      (∀ i, i<4 → F i=2*(t*(3*r-1))) ∧ total F 0 n-r*t*n<M := by
  obtain ⟨n,f,g,a,b,i⟩ := (exactUnit s.hr s.ht).mp c
  let d := t*(3*r-1)
  have d0 : 0<d := Int.mul_pos s.ht (by have := s.hr;omega)
  let k := (8*d-M).toNat+4
  have k0 : 4≤k := by unfold k;omega
  have nk : 4≤n*k := by
    have := Nat.mul_le_mul_right k a.hn
    omega
  have l : Boxes.Good r d (n*k) f g :=
    ⟨by omega,fun i=> periodMul a.pf i k,fun i=>periodMul a.pg i k,a.hf,a.hg,a.tr,a.cc⟩
  let F := raised (n*k) d f
  have v (i : Nat) : F i≤2*d ∧ f i≤F i := by unfold F raised;have := b i;unfold d;split <;> omega
  have pf : per (n*k) F := by
    intro j; unfold F raised;rw [Nat.add_mod_right,l.pf]
  have u (i : Nat) (h : i<4) : F i=2*d := by
    unfold F raised
    rw [Nat.mod_eq_of_lt (show i<n*k by omega),ite_eq_left h]
  refine ⟨n*k,F,_,greater l pf (fun i=>(v i).2) (Int.le_refl d),fun i=>(v i).1,u,?_⟩
  have e := cost nk d0 a.hf b
  rw [laps a.pf 0 k,i] at e
  have m : 8*d-(k:Int)<M := by unfold k;omega
  change total (raised (n*k) d f) 0 (n*k)-r*t*(↑(n*k):Int)<M
  rw [Int.natCast_mul]
  grind
end E612.Anchor
