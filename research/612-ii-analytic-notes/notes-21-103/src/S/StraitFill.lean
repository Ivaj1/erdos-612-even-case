import StraitSlide
namespace E612.Strait
set_option maxHeartbeats 3200000
def Positive (n m : Nat) (a : Mat) :=
  ∀ i, i<n → ∀ j, j<m → 0<a i j
def Topped (n m : Nat) (a : Mat) (v : Vec) (x : Mat) :=
  ∀ i, i<n → ∀ k, k<n → i<k → ∀ j, j<m → 0<x k j → row m a x i = v i
def Shot (n m : Nat) (a b : Mat) (v w : Vec) (x : Mat) :=
  Feasible n m a b v w x ∧ Topped n m a v x ∧ Topped m n b w (tr x)

variable {i j k l n m : Nat} {a b : Mat} {v w : Vec} {x : Mat}

theorem topRight (y : Mat) (lt : i<k) (kn : k<n) (jm : j<m) (pos : 0<y k j) (nn : ∀ p, p<n → ∀ q, q<m → 0≤y p q) :
    ∃ S, S<m ∧ Last n m y i S ∧ ∃ K, K<n ∧ i<K ∧ 0<y K S := by
  let Q := fun s => ∃ k, k<n ∧ i<k ∧ 0<y k s
  obtain ⟨S,⟨sm,r⟩,high⟩ := finiteBest (List.range m) (fun u => (u:Rat)) Q
    ⟨j,List.mem_range.mpr jm,k,kn,lt,pos⟩
  refine ⟨S,List.mem_range.mp sm,?_,r⟩
  intro u un iu t tm st
  by_cases z : 0<y u t
  · have := Rat.natCast_le_natCast.mp (high t ⟨List.mem_range.mpr tm,u,un,iu,z⟩)
    omega
  have := nn u un t tm;grind

theorem portion {a b c : Rat} (h : 0<a) (k : 0<b) (l : 0<c) :
    ∃ t, 0<t ∧ t≤b ∧ a*t≤c := by
  have y := Rat.div_mul_cancel (a:=c) (b:=a) (by grind)
  have f : 0<c/a := by
    by_cases v : 0<c/a
    · exact v
    have := Rat.mul_nonneg (show 0≤-(c/a) by grind) (show 0≤a by grind)
    grind
  have := Rat.mul_nonneg (show 0≤a by grind) (show 0≤c/a-min b (c/a) by grind)
  exact ⟨min b (c/a),by grind,by grind,by grind⟩

theorem fill (e : Best n m a b v w x) (q : Positive n m a) (f : Rising m n b) :
    Topped n m a v x := by
  intro i p k kn lt j jm pos
  have b0 := e.1.2.2.1 i p
  by_cases l : row m a x i=v i
  · exact l
  obtain ⟨s,sm,h,K,km,ik,c⟩ := topRight x lt kn jm pos e.1.1
  obtain ⟨u,h0,h1,h2⟩ := portion (q i p s sm) c (show 0<v i-row m a x i by grind)
  obtain ⟨m0,m1⟩ := canSlide e.1 ik km sm c h h0 h1
  have m2 := rowMove e.1 ik sm h0 (Rat.le_of_lt (q K km s sm))
      (show row m a x i+a i s*u≤v i by grind)
  have m3 := columnMove e.1 ik km sm h0 f
  obtain ⟨l1,l2⟩ := strictMove x ik km sm h0
  have := e.2 _ ⟨m0,m1,m2,m3⟩ l1
  grind

theorem saturate (e : Feasible n m a b v w x)
    (pa : Positive n m a) (pb : Positive m n b) (ma : Rising n m a) (mb : Rising m n b) :
    ∃ z, Shot n m a b v w z ∧ total n m one z=total n m one x := by
  obtain ⟨z,k,h⟩ := select e
  exact ⟨z,⟨k.1,fill k pa mb,fill (turnBest k) pb ma⟩,h⟩

theorem reduce (e : Feasible n m a b v w x)
    (pa : Positive n m a) (pb : Positive m n b) (ma : Rising n m a) (mb : Rising m n b)
    {t : Rat} (bound : ∀ z, Shot n m a b v w z → total n m one z≤t) :
    total n m one x ≤ t := by
  obtain ⟨z,k,h⟩ := saturate e pa pb ma mb
  rw [←h]
  exact bound z k
end E612.Strait
