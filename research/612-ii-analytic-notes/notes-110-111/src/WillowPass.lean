import WillowRestore
namespace E612.Willow
open HalfCore Spruce
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t k A B C D X Y Z M : Int} {a u w v x y R L T : Seq} {i j n : Nat}

def rounds (v : Seq) : Nat → Seq
  | 0 => v
  | j+1 => let z:=rounds v j; rem z (move z)
def frozen (v : Seq) := ∀ i, move v i=0

theorem basic (p : per n v) (j : Nat) :
    per n (rounds v j) ∧ total (rounds v j) 0 n=total v 0 n ∧
    (∀ i,0<rounds v j i → 0<v (i+3*j)) := by
  induction j with
  | zero => exact ⟨p,rfl,fun i q=>by simpa [rounds] using q⟩
  | succ j ih =>
    let g:=special ih.1
    rw [rounds]
    refine ⟨leftOver ih.1 g,(conserve ih.1 g).trans ih.2.1,?_⟩
    intro i m
    rw [show i+3*(j+1)=i+3+3*j by omega]
    exact ih.2.2 _ ((parts g i).2.2 m)

theorem keeps (pos : 0<n) (p : per n v) (k : Int) (j : Nat) :
    possible v n k ↔ possible (rounds v j) n k := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih =>
    have t:=(basic p j).1
    exact ih.trans (preserve pos t (special t) k)

theorem budget (p : per n v) :
    total (need (rem v (move v))) 0 n + total (move v) 0 n=total (need v) 0 n := by
  have a (i j : Nat) :
      total (need (rem v (move v))) i j+total (move v) (i+2) j=total (need v) (i+3) j := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      rw [total,total,total,(parts (special p) i).1]
      have b:=ih (i+1)
      rw [show i+1+2=i+2+1 by omega,show i+1+3=i+3+1 by omega] at b
      omega
  have b:=a 0 n
  have pv : per n (need v):=by intro i;unfold need;rw [p]
  rw [around pv,around (special p).1] at b;exact b

theorem stop (pos : 0<n) (p : per n v) :
    ∃ j : Nat, (j:Int)≤total (need v) 0 n ∧ frozen (rounds v j) := by
  let w (j : Nat) := total (need (rounds v j)) 0 n
  have ne (j : Nat) : 0≤w j := totalNonneg _ (by intro;unfold need;omega) 0 n
  by_cases g : ∃ j : Nat, (j:Int)≤total (need v) 0 n ∧ frozen (rounds v j)
  · exact g
  have drop (j : Nat) (u : (j:Int)≤w 0) : w (j+1)<w j := by
    have vj:=(basic p j).1
    have m:=special vj
    have ex : ∃ i,move (rounds v j) i ≠ 0 := by
      by_cases k : ∃ i,move (rounds v j) i ≠ 0
      · exact k
      exact False.elim (g ⟨j,u,fun i=>Classical.byContradiction fun a=>k ⟨i,a⟩⟩)
    obtain ⟨i,b⟩:=ex
    have s : 0<total (move (rounds v j)) 0 n := by
      rw [←around m.1 i]
      cases n with
      | zero => omega
      | succ n =>
        rw [total]
        have z:=(m.2 i).1
        have :=totalNonneg (move (rounds v j)) (fun k=>(m.2 k).1) (i+1) n
        omega
    have :=budget vj
    unfold w;rw [rounds];dsimp only;omega
  have d (j : Nat) (u : (j:Int)≤w 0+1) : w j≤w 0-j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have :=ih (by omega);have :=drop j (by omega);omega
  have :=ne 0
  have :=d ((w 0).toNat+1) (by omega)
  have :=ne ((w 0).toNat+1)
  omega

theorem fromHeight (pos : 0<n) (p : per n v) (b : ∀ i, need v i≤k) :
    ∃ j : Nat, (j:Int)≤n*k ∧ frozen (rounds v j) := by
  have a (i j : Nat) : total (need v) i j≤j*k := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih =>
      rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
      have :=b i;have :=ih (i+1);omega
  obtain ⟨j,x,y⟩:=stop pos p
  exact ⟨j,Int.le_trans x (a 0 n),y⟩


end E612.Willow
