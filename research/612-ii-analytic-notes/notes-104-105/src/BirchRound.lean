import BirchSlots
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

def cut (a : Seq) (e : Int) (i : Nat) := total a 0 i / e
def roundAt (a : Seq) (e : Int) (i : Nat) := cut a e (i+1) - cut a e i

theorem jump (a : Seq) (e : Int) (i j : Nat) :
    total (roundAt a e) i j = cut a e (i+j)-cut a e i := by
  induction j generalizing i with
  | zero => simp [total]
  | succ j ih =>
    rw [total,ih,roundAt,show i+1+j=i+(j+1) by omega];omega

theorem up (he : 0<e) (lo : k*e≤total a i j) :
    k≤total (roundAt a e) i j := by
  rw [jump];unfold cut
  rw [join,Nat.zero_add]
  have g:=Int.ediv_le_ediv he (Int.add_le_add_left lo (total a 0 i))
  rw [Int.add_mul_ediv_right _ _ (by omega)] at g;omega

theorem down (he : 0<e) (hi : total a i j≤k*e) :
    total (roundAt a e) i j≤k := by
  rw [jump];unfold cut
  rw [join,Nat.zero_add]
  have g:=Int.ediv_le_ediv he (Int.add_le_add_left hi (total a 0 i))
  rw [Int.add_mul_ediv_right _ _ (by omega)] at g;omega

theorem lapsCut (he : 0<e) (p : per n a) (i : Nat) :
    cut a e (i+n*e.toNat)=cut a e i + total a 0 n := by
  unfold cut
  rw [join,Nat.zero_add,laps p,Int.toNat_of_nonneg (by omega),
    Int.add_mul_ediv_left _ _ (by omega)]

theorem levels (he : 0<e) (s : Slots r v a e) :
    Slots r v (roundAt a e) 1 := by
  have h {i j : Nat} (l : e≤total a i j) : 1≤total (roundAt a e) i j :=
    up he (by rw [Int.one_mul];exact l)
  intro i _ _ q
  obtain ⟨w,b,c⟩:=s i q
  exact ⟨h w,fun u=>⟨h (b u).1,h (b u).2⟩,fun u=>h (c u)⟩

theorem repeatBudget (he : 0<e) (p : per n a) (l : ∀ i, 0≤a i)
    (u : ∀ i, a i≤(2*(t*(3*r-1))-(v i).a)*e) :
    Budget r t (n*e.toNat) v (roundAt a e) := by
  constructor
  · intro i
    unfold roundAt
    rw [show i+n*e.toNat+1=i+1+n*e.toNat by omega,lapsCut he p,lapsCut he p];omega
  · intro i
    have z:=up (k:=0) (i:=i) (j:=1) (a:=a) he (by simpa [total] using l i)
    simpa [total] using z
  intro i
  have z:=down (k:=2*(t*(3*r-1))-(v i).a) (i:=i) (j:=1) (a:=a) he (by simpa [total] using u i)
  simp only [total,Int.add_zero] at z;omega
end E612.Birch
