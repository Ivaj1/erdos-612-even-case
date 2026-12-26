import Odd.Chamber

/-! Integer rays of exact contacts. The stronger pair inequalities
leave one unit of room for rounding the middle clique count. -/
namespace E612.Odd.Chamber
open Port Scalar
set_option maxHeartbeats 4600000

structure Ray where
  weight : ℕ
  slope : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  p : ℕ
  q : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  k : ℕ

def Ray.row (u : Ray) (n : ℕ) : Row :=
  ⟨u.weight + n*u.slope,(u.x+n*u.i,u.p),(u.y+n*u.j,u.q),(u.z+n*u.k,u.w)⟩

def spare (r x y p q : ℕ) := x*q+y*p+p*q ≤ 2*r*p*q
instance (r x y p q) : Decidable (spare r x y p q) := by unfold spare;infer_instance

theorem reserve {r x y p q : ℕ} (hx : 0<x) (hy : 0<y) (hp : 0<p) (hq : 0<q)
    (ok : spare r x y p q) :
    let m := (y-1)/q+1
    m < 2*r ∧ x ≤ (2*r-m)*p := by
  let m := (y-1)/q+1
  have low := Nat.div_mul_le_self (y-1) q
  have up : m*q ≤ y+q := by unfold m;rw [Nat.add_mul,one_mul];omega
  have f : x+m*p ≤ 2*r*p := by
    apply le_of_mul_le_mul_right _ hq
    have w := Nat.mul_le_mul_left p up
    unfold spare at ok
    rw [Nat.add_mul,show m*p*q=p*(m*q) by ring]
    rw [Nat.mul_add, Nat.mul_comm p y] at w
    omega
  have lt : m < 2*r := lt_of_mul_lt_mul_right (by omega : m*p < 2*r*p) (by omega)
  exact ⟨lt,by rw [Nat.sub_mul];exact Nat.le_sub_of_add_le f⟩

theorem turnSpare {r x y p q : ℕ} (h : spare r x y p q) :
    spare r y x q p := by
  unfold spare at *
  rw [Nat.add_comm (y*p),Nat.mul_comm q p,mul_right_comm (2*r)]
  exact h

theorem triple {r x y z p q w : ℕ}
    (hy : 0<y) (hq : 0<q) (u : (y-1)/q+1 ≤ 2*r)
    (a : x ≤ (2*r-((y-1)/q+1))*p) (b : z ≤ (2*r-((y-1)/q+1))*w) :
    contact (2*r) x y z p q w := by
  have h := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self ((y-1)/q))
  rw [Nat.succ_eq_add_one] at h
  unfold contact
  dsimp only
  rw [Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le b]
  exact ⟨u,by omega⟩

theorem frame_of_spare {r d x y z p q w : ℕ}
    (hp : 0<p) (hq : 0<q) (hw : 0<w) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (pc : p≤d) (_qc : q≤d) (wc : w≤d)
    (l : q<z+p) (h : q<x+w) (e : x+y+z=d+q)
    (s : spare r x y p q) (u : spare r z y w q) :
    Frame r d x y z p q w := by
  obtain ⟨i₁,i₂⟩ := reserve hy hx hq hp (turnSpare s)
  obtain ⟨j₁,j₂⟩ := reserve hx hy hp hq s
  have k := (reserve hz hy hw hq u).2
  obtain ⟨v₁,v₂⟩ := reserve hy hz hq hw (turnSpare u)
  refine ⟨hx,by omega,hy,by omega,hz,by omega,hp,hq,hw,e,by omega,by omega,
    by omega,by omega,?_,triple hy hq j₁.le j₂ k,?_⟩
  · apply triple hx hp i₁.le _ i₂
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · apply triple hz hw v₁.le v₂
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))

def stable (a b i j : ℤ) :=
  (a < b ∧ i ≤ j) ∨ (a = b ∧ i = j) ∨ (b < a ∧ j ≤ i)
instance (a b i j) : Decidable (stable a b i j) := by unfold stable;infer_instance

theorem same {a b i j : ℤ} (s : stable a b i j) (n : ℕ) :
    compare (a+n*i) (b+n*j) = compare a b := by
  have hn := Int.natCast_nonneg n
  change compareOfLessAndEq (a+n*i) (b+n*j) = compareOfLessAndEq a b
  rcases s with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · simp [compareOfLessAndEq,u,add_lt_add_of_lt_of_le u (mul_le_mul_of_nonneg_left v hn)]
  · simp [u,v,compareOfLessAndEq]
  · have h := add_lt_add_of_lt_of_le u (mul_le_mul_of_nonneg_left v hn)
    simp [compareOfLessAndEq,h.not_gt,h.ne',u.not_gt,u.ne']

def steady (x y i j : ℤ) :=
  stable x 0 i 0 ∧ stable y 0 j 0 ∧ stable (-x-y) 0 (-i-j) 0 ∧
  stable x y i j ∧ stable x (-x-y) i (-i-j) ∧ stable y (-x-y) j (-i-j)
instance (x y i j) : Decidable (steady x y i j) := by unfold steady;infer_instance

theorem same_key {x y i j r t : ℕ}
    (s : steady ((x:ℤ)-↑(r*t)) ((y:ℤ)-↑(r*t)) ((i:ℤ)-t) ((j:ℤ)-t))
    (n p q : ℕ) :
    key (r+n) t (x+n*i,p) (y+n*j,q) = key r t (x,p) (y,q) := by
  obtain ⟨a,b,c,d,e,f⟩ := s
  let X := (x:ℤ)-↑(r*t)
  let Y := (y:ℤ)-↑(r*t)
  let I := (i:ℤ)-t
  let J := (j:ℤ)-t
  have A := same a n
  have B := same b n
  have C := same c n
  simp only [mul_zero,add_zero] at A B C
  have ex : ((x+n*i:ℕ):ℤ)-↑((r+n)*t)=X+n*I := by unfold X I;push_cast;ring
  have ey : ((y+n*j:ℕ):ℤ)-↑((r+n)*t)=Y+n*J := by unfold Y J;push_cast;ring
  have ez : -(X+n*I)-(Y+n*J) = -X-Y+n*(-I-J) := by ring
  simp only [key,ex,ey,ez]
  congr 1
  · exact same d n
  · exact same e n
  · exact same f n

def sane (r t : ℕ) (u : Ray) :=
  let d := t*(3*r-1)
  2≤r ∧ 0<u.x ∧ 0<u.y ∧ 0<u.z ∧ 0<u.p ∧ 0<u.q ∧ 0<u.w ∧
  u.p≤d ∧ u.q≤d ∧ u.w≤d ∧ u.q<u.z+u.p ∧ u.q<u.x+u.w ∧
  u.x+u.y+u.z=d+u.q ∧ u.i+u.j+u.k=3*t ∧
  spare r u.x u.y u.p u.q ∧ spare r u.z u.y u.w u.q ∧
  u.i*u.q+u.j*u.p ≤ 2*u.p*u.q ∧ u.k*u.q+u.j*u.w ≤ 2*u.w*u.q

instance (r t u) : Decidable (sane r t u) := by unfold sane;dsimp;infer_instance

def stays (r t : ℕ) (u : Ray) :=
  let X := (u.x:ℤ)-↑(r*t)
  let Y := (u.y:ℤ)-↑(r*t)
  let Z := (u.z:ℤ)-↑(r*t)
  let I := (u.i:ℤ)-t
  let J := (u.j:ℤ)-t
  let K := (u.k:ℤ)-t
  steady X Y I J ∧ steady Y Z J K ∧ steady Z Y K J ∧ steady Y X J I
instance (r t u) : Decidable (stays r t u) := by unfold stays;dsimp;infer_instance

theorem grow {r x y p q i j : ℕ} (s : spare r x y p q)
    (c : i*q+j*p ≤ 2*p*q) (n : ℕ) :
    spare (r+n) (x+n*i) (y+n*j) p q := by
  unfold spare at *
  linarith only [s,Nat.mul_le_mul_left n c]

theorem safe {r t : ℕ} {u : Ray} (e : sane r t u) (n : ℕ) :
    let a := u.row n
    Port.valid (r+n) (r+n) t (r+n) a.a a.b a.c := by
  obtain ⟨hr,hx,hy,hz,hp,hq,hw,pc,qc,wc,l,h,eq,s,b,c,g,k⟩ := e
  have d : t*(3*(r+n)-1)=t*(3*r-1)+n*(3*t) := by
    rw [show 3*(r+n)-1=3*r-1+3*n by omega,Nat.mul_add];ring
  have step : u.x+n*u.i+(u.y+n*u.j)+(u.z+n*u.k)=t*(3*(r+n)-1)+u.q := by
    rw [d,←s]
    linear_combination eq
  simp only [Ray.row,Port.valid,Nat.sub_self,zero_mul,Nat.sub_zero]
  refine ⟨by omega,le_rfl,le_rfl,by omega,by omega,by omega,?_⟩
  exact frame_of_spare hp hq hw (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) step (grow b g n) (grow c k n)

end E612.Odd.Chamber
