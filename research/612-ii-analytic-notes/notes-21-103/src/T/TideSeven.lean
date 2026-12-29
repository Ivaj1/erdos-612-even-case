import TideList
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

open HalfCore

def turn (i : Nat) (a b c d e f g : Int) : Int :=
  match i % 7 with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

def sevenA (r : Int) (i : Nat) := turn i
  (r/3) (13*r-15) (14*r+19-r/3) (r/3+1) (13*r-28) (27*r-9) (27*r-9)
def sevenU (r : Int) (i : Nat) := turn i
  (13*r-15+r/3) 13 14 1 (13*r-27+r/3) (40*r-37) (27*r-9+r/3)
def sevenK (r : Int) (i : Nat) := turn i 1 (r-1) (r+1) (r/3+1) 1 1 1

theorem wheel (hr : 16≤r) (i : Nat) :
    1≤sevenA r i ∧ sevenA r i≤2*(27*r-9) ∧ 0<sevenU r i ∧
    1≤sevenK r i ∧ sevenA r i≤sevenK r i*sevenU r i ∧
    sevenK r i+sevenK r (i+1)≤2*r ∧
    sevenA r i+sevenA r (i+1)+sevenA r (i+2)=9*(3*r-1)+sevenU r (i+1) := by
  have a : (i+1)%7=(i%7+1)%7 := by omega
  have b : (i+2)%7=(i%7+2)%7 := by omega
  have v : i%7=0 ∨ i%7=1 ∨ i%7=2 ∨ i%7=3 ∨ i%7=4 ∨ i%7=5 ∨ i%7=6 := by omega
  unfold sevenA sevenU sevenK turn
  rw [a,b]
  rcases v with v|v|v|v|v|v|v <;> rw [v] <;> simp <;> omega

theorem exactK (hy : 1≤y) (hp : 0<p) (hq : 0<q) (hw : 0<w)
    (a : 1≤i) (b : 1≤j) (u : x≤i*p) (v : z≤j*w)
    (d : y≤c*q) (e : i+c≤2*r) (f : c+j≤2*r) :
    ∃ m, Contact r x y z p q w m := by
  let m := (y-1)/q+1
  have z0 := Int.emod_nonneg (y-1) (show q≠0 by omega)
  have z1 := Int.emod_lt_of_pos (y-1) hq
  have t := Int.emod_add_mul_ediv (y-1) q
  have h : (m-1)*q<y ∧ y≤m*q := by unfold m;grind
  have g : m≤c := by
    by_cases k : m≤c
    · exact k
    have := Int.mul_le_mul_of_nonneg_right (show c≤m-1 by omega) (show 0≤q by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_right (show i≤2*r-m by omega) (show 0≤p by omega)
  have := Int.mul_le_mul_of_nonneg_right (show j≤2*r-m by omega) (show 0≤w by omega)
  exact ⟨m,h.1,h.2,by omega,by omega⟩

theorem witness (hr : 16≤r) :
    per 7 (sevenA r) ∧ per 7 (sevenU r) ∧
    (∀ i, 1≤sevenA r i ∧ sevenA r i≤2*(27*r-9) ∧ 0<sevenU r i ∧
      sevenA r i+sevenA r (i+1)+sevenA r (i+2)=9*(3*r-1)+sevenU r (i+1)) ∧
    Checks r (sevenA r) (sevenU r) ∧ total (sevenA r) 0 7=94*r+r/3-41 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold sevenA turn;rw [show (i+7)%7=i%7 by omega]
  · intro i;unfold sevenU turn;rw [show (i+7)%7=i%7 by omega]
  · intro i;have := wheel hr i;omega
  · intro i
    obtain ⟨_,_,hi,ki,ai,si,_⟩ := wheel hr i
    obtain ⟨hj,_,uj,_,aj,sj,_⟩ := wheel hr (i+1)
    obtain ⟨_,_,uk,kk,ak,_,_⟩ := wheel hr (i+2)
    exact exactK hj hi uj uk ki kk ai ak aj si sj
  simp [total,sevenA,turn];omega
end E612.Tide
