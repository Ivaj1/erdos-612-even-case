import Odd.BeamFlex

/-! A 12-bit version of the C11 check. The coordinates are derived from
the very same literal axes as in CreditLoad. The bound on each factor
in the reconstruction is adjusted to cover radii through 2047.
Adapted from Check, Sound, Credit, BeamFlex and AnchorBox. -/
namespace E612.Odd.Table
open Words Credit
set_option maxHeartbeats 3000000

section
variable (T : Table)
def C12 (i : Nat) := cut T.N 4095 (T.xyz i)
def S12 (i : Nat) := T.C12 i + T.C12 (next i)
def grid12 : Bool :=
  T.C12 0 + T.C12 1 * (T.R+1) == stairs T.N + T.const (T.R * (T.R+2)) &&
  T.C12 0 + T.C12 1 + T.C12 2 == T.const (4*T.R) &&
  T.empty (ge T.N (T.C12 0) (T.const (2*T.R+1))) &&
  T.empty (ge T.N (T.const T.R) (T.C12 0 + T.const 1))

def target12 (i w : Nat) : Nat :=
  ge T.N (T.C12 i) (T.const (T.R+1)) &&&
  ge T.N (T.C12 (next i)) (T.const (T.R+1)) &&&
  ge T.N (T.const (T.R + T.k*w)) (T.C12 (next i)) &&&
  ge T.N (T.const (2*T.R + T.d+w)) (T.S12 i + T.const 1)

end

theorem hC12 (T : Table) (i : Nat) : Has T.N (T.C12 i) (dig (T.C12 i)) := has_cut _ _ (by decide)
theorem hS12 (T : Table) (i : Nat) :
    Has T.N (T.S12 i) (fun j => dig (T.C12 i) j + dig (T.C12 (next i)) j) :=
  (T.hC12 i).add (T.hC12 (next i))

namespace Broad
variable {T : Table} {j : Nat}
theorem bC12 (i : Nat) (hj : j < T.N) : dig (T.C12 i) j ≤ 4095 := cut_le _ (by decide) hj

section
variable (T : Table)
def walls12 (K B i : ℕ) : Bool :=
  let mask := ge T.N (T.C12 i) (T.const T.R) &&&
    ge T.N (T.C12 (next i)) (T.const T.R) &&&
    ge T.N (T.const (3*T.R)) (T.S12 i + T.const 1)
  let h := ht T i
  let v := stepY T i h + T.const (K+1)
  T.empty (mask &&& ge T.N h v) &&
  T.empty (mask &&& ge T.N (stepX T i 1 h) v) &&
  T.empty (ge T.N (h + T.const (B + K*T.h))
    (ht T (next i) + T.const (K*T.U+1)))

def legal12 (i u w : ℕ) :=
  ge T.N (T.const (T.R*w + T.R*u + T.k*u*w))
    (T.C12 i*w + T.C12 (next i)*u)

def row12 (K B i w : ℕ) : Bool :=
  T.empty (ge T.N (adj T i w) (T.const (B+1))) &&
  (w == T.U ||
  let dest := T.target12 i w &&&
    ge T.N (T.const (T.R+T.k*w)) (T.C12 (next i) + T.const 1)
  let src := ht T i + T.const (K*T.h)
  let n := T.U-w
  let dst := stepX T i n (ht T (next i)) + stepX T i n (adj T (next i) w) +
     T.const (K*w+1)
  (List.range T.U).all fun a =>
    let u := a+1
    T.empty ((if u = T.U then dest else dest &&& legal12 T i u w) &&&
      ge T.N (src + adj T i u) dst))

end

def localWall (T : Table) (K i u : ℕ) :=
  T.empty (ge T.N (ht T i + adj T i u + T.const (K*T.h))
    (ht T (next i) + T.const (K*T.U+1))) &&
  T.empty (ge T.N (T.S12 i) (T.const (3*T.R)) &&& ge T.N (adj T i u) (T.const 1))

def shape (T : Table) : Bool :=
  T.R ≤ 2047 && T.U ≤ 60 && T.k ≤ 192 && T.h ≤ 42 &&
  T.h ≤ 2*(T.U+1) && T.M+2 ≤ 2*T.d

structure Checked (T : Table) (K B : ℕ) : Prop where
  size : shape T = true
  grid : T.grid12 = true
  param : 0 < K ∧ K ≤ 64 ∧ B ≤ 255 ∧ 0 < T.U
  boundary : ∀ i < 3, walls12 T K 0 i = true
  collar : ∀ i < 3, ∀ u < T.U, localWall T K i (u+1) = true
  rows : ∀ i < 3, ∀ w < T.U, row12 T K B i (w+1) = true

variable {T : Table} {K b i j u w x y z c e f n a : Nat}

theorem Checked.bounds (ok : Checked T K b) :
    T.d ≤ 2047 ∧ T.U ≤ 60 ∧ T.k ≤ 192 ∧ T.h ≤ 42 ∧
    T.h ≤ 2*(T.U+1) ∧ T.M + 2 ≤ 2*T.d ∧ T.R ≤ 2047 ∧ T.N ≤ 4194304 ∧ T.M ≤ 122 := by
  have h := ok.size
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : T.R ≤ 2047 := by omega
  have he : T.R=T.d+T.U := rfl
  have hn := Nat.mul_le_mul (show T.R + 1 ≤ 2048 by omega) (show T.R + 1 ≤ 2048 by omega)
  unfold N M
  unfold M at h
  omega

private theorem factor (h : x ≤ 2047) (h' : y ≤ 4095) : y*(x+1) ≤ 4095*2048 :=
  Nat.mul_le_mul h' (by omega)

theorem coords (ok : Checked T K b) (hs : x+y+z = T.R) :
    let j := x + y*(T.R+1)
    j < T.N ∧ dig (T.C12 0) j = T.R+x ∧ dig (T.C12 1) j = T.R+y ∧ dig (T.C12 2) j = T.R+z := by
  let j := x + y*(T.R+1)
  have hj : j < T.N := by
    have := Nat.mul_le_mul_right (T.R+1) (show y ≤ T.R by omega)
    unfold j N
    rw [Nat.add_mul T.R 1, Nat.one_mul]
    omega
  have bo := ok.bounds
  have hr : T.R ≤ 2047 := by omega
  have hh := ok.grid
  simp only [Table.grid12, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨he,hz⟩,hb⟩,ha⟩ := hh
  have hx : dig (T.C12 0) j ≤ 2*T.R := by
    have hp := valid hb hj
    rw [flag_ge (T.hC12 0) (T.hK _) (fun l hl => by have := bC12 0 hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj] at hp
    omega
  have hl : T.R ≤ dig (T.C12 0) j := by
    have hp := valid ha hj
    rw [flag_ge (T.hK _) ((T.hC12 0).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (fun l hl => by have := bC12 0 hl; unfold H; omega) hj] at hp
    omega
  have h1 := ((T.hC12 0).add ((T.hC12 1).mul (T.R+1))).get
    (by intro l hh; have := bC12 0 hh; have := factor hr (bC12 1 hh); unfold B; omega) hj
  have hj' : Has T.N (stairs T.N) (fun l => l) := pack_stairs T.N
  have h2 := (hj'.add (T.hK (T.R*(T.R+2)))).get
    (by intro l hh; have := Nat.mul_le_mul hr (show T.R+2 ≤ 2049 by omega); unfold B; omega) hj
  rw [he, h2] at h1
  have hj0 : j + T.R * (T.R+2) = T.R+x+(T.R+y)*(T.R+1) := by
    unfold j
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_two]
    ac_rfl
  have heq : dig (T.C12 1) j = T.R+y := by
    rcases Nat.lt_trichotomy (dig (T.C12 1) j) (T.R+y) with h|h|h
    · have h0 := Nat.mul_le_mul_right (T.R+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h0
      omega
    · exact h
    · have h0 := Nat.mul_le_mul_right (T.R+1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h0
      omega
  rw [heq] at h1
  have h3 := (((T.hC12 0).add (T.hC12 1)).add (T.hC12 2)).get (by
    intro l hh; have := bC12 0 hh; have := bC12 1 hh; have := bC12 2 hh; unfold B; omega) hj
  rw [hz, (T.hK _).get (fun _ _ => by unfold B; omega) hj] at h3
  have h4 : dig (T.C12 0) j = T.R+x := by omega
  have h5 : dig (T.C12 2) j = T.R+z := by omega
  exact ⟨hj, h4, heq, h5⟩

theorem location (ok : Checked T K b) (hi : i < 3) (he : c+e ≤ T.R) :
    let j := T.index i c e
    j < T.N ∧ dig (T.C12 i) j = T.R+c ∧ dig (T.C12 (next i)) j = T.R+e := by
  let z := T.R-(c+e)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨h,a,b,_⟩ := coords ok (show c+e+z = T.R by unfold z; omega)
    exact ⟨h,a,b⟩
  · obtain ⟨h,_,a,b⟩ := coords ok (show z+c+e = T.R by unfold z; omega)
    exact ⟨h,a,b⟩
  · obtain ⟨h,b,_,a⟩ := coords ok (show e+z+c = T.R by unfold z; omega)
    exact ⟨h,a,b⟩

theorem target_flag (ok : Checked T K b) (hi : i < 3) (hu : w ≤ T.U)
    (hc : 0 < c) (he : 0 < e) (hce : c+e < T.d+w) (hw : e ≤ T.k*w) :
    flag (T.target12 i w) (T.index i c e) := by
  have hb := ok.bounds
  have hk := Nat.mul_le_mul (show T.k ≤ 192 by omega) (show w ≤ 60 by omega)
  obtain ⟨hj,hx,hy⟩ := location ok hi (show c+e ≤ T.R by unfold R; omega)
  unfold target12
  rw [flag_and, flag_and, flag_and,
    flag_ge (T.hC12 i) (T.hK _) (by intro l hl; have := bC12 i hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hC12 (next i)) (T.hK _) (by intro l hl; have := bC12 (next i) hl; unfold H; omega)
      (fun _ _ => by unfold H; omega) hj,
    flag_ge (T.hK _) (T.hC12 (next i)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC12 (next i) hl; unfold H; omega) hj,
    flag_ge (T.hK _) ((T.hS12 i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC12 i hl; have := bC12 (next i) hl; unfold H; omega) hj]
  omega

theorem horizontal (ok : Checked T K b) (hi : i < 3) (hc : c+n+e ≤ T.R) (a : ℕ) :
    dig (stepX T i n a) (T.index i c e) =
      dig a (T.index i (c+n) e) &&& 65535 := by
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hz : T.R-(c+e) = T.R-(c+n+e)+n := by omega
  rw [stepX, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [ite_true, dig_right, index]
    congr 2
    omega
  · simp only [ite_false, Nat.reduceEqDiff, ite_true, dig_right, index, hz]
    congr 2
    ring
  · have h : T.index 2 c e = T.index 2 (c+n) e + (T.R+1)*n := by
      simp only [index, ite_false, Nat.reduceEqDiff, hz]
      ring
    simp only [ite_false, Nat.reduceEqDiff, h, dig_left]

theorem vertical (ok : Checked T K b) (hi : i < 3) (hc : c+e+1 ≤ T.R) :
    dig (stepY T i (ht T i)) (T.index i c e) = height T i c (e+1) := by
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have hj' := (location ok hi (show c+(e+1) ≤ T.R by omega)).1
  have hz : T.R-(c+e) = T.R-(c+(e+1))+1 := by omega
  rw [stepY, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj]
  suffices h : dig (if i = 0 then ht T i >>> (24*(T.R+1)) else
      if i = 1 then ht T i <<< (24*1) else ht T i <<< (24*T.R)) (T.index i c e) =
        dig (ht T i) (T.index i c (e+1)) by
    rw [h, height, ht, cut, dig_and, (Has.const T.N 65535).get (fun _ _ => by decide) hj',
      Nat.and_assoc, Nat.and_self]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · simp only [ite_true, dig_right, index]
    congr 1
    ring
  · have h : T.index 1 c e = T.index 1 c (e+1) + 1 := by
      simp only [index, ite_false, ite_true, Nat.reduceEqDiff, hz]
      omega
    simp only [ite_false, ite_true, Nat.reduceEqDiff, h, dig_left]
  · have h : T.index 2 c e = T.index 2 c (e+1) + T.R := by
      simp only [index, ite_false, Nat.reduceEqDiff, hz]
      ring
    simp only [ite_false, Nat.reduceEqDiff, h, dig_left]

variable {T : Table} {K b i j u w x y z c e f : Nat}


theorem reserve (ok : Checked T K b) (hi : i < 3) (hu : 1 ≤ u) (hu' : u ≤ T.U)
    (he : c+e+f=T.R) :
    height T i c e + addend T i c e u + K*T.h ≤ height T (next i) e f + K*T.U ∧
    (c+e=T.R → addend T i c e u = 0) := by
  obtain ⟨hj,hx,hy⟩ := location ok hi (show c+e≤T.R by omega)
  have h := ok.collar i hi (u-1) (by omega)
  rw [Nat.sub_add_cancel hu,localWall,Bool.and_eq_true] at h
  have z := valid h.1 hj
  have v := valid h.2 hj
  have hb := ok.bounds
  have p := ok.param
  have := Nat.mul_le_mul p.2.1 (show T.h ≤ 42 by omega)
  have := Nat.mul_le_mul p.2.1 (show T.U ≤ 60 by omega)
  rw [flag_ge (((hh i).add (ha i u)).add (T.hK _)) ((hh (next i)).add (T.hK _))
    (by intro l hl; have := bh i hl; have := ba i u hl; unfold H; omega)
    (by intro l hl; have := bh (next i) hl; unfold H; omega) hj] at z
  rw [flag_and,
      flag_ge (T.hS12 i) (T.hK _)
        (by intro l hl; have := bC12 i hl; have := bC12 (next i) hl; unfold H; omega)
        (by intro l hl; unfold H;omega) hj,
      flag_ge (ha i u) (T.hK _) (by intro l hl; have := ba i u hl; unfold H; omega)
        (fun _ _ => by unfold H;omega) hj] at v
  unfold height addend
  rw [← rotate hi he]
  omega

theorem slopes (ok : Checked T K b) (hi : i < 3) (hc : c+e+1 ≤ T.R) :
    height T i c e ≤ height T i c (e+1)+K ∧
    height T i (c+1) e ≤ height T i c (e+1)+K := by
  have h := ok.boundary i hi
  simp only [walls12, Bool.and_eq_true] at h
  obtain ⟨hj,hn,hm⟩ := location ok hi (show c+e ≤ T.R by omega)
  have hb := ok.bounds
  have hk := ok.param
  have m : flag (ge T.N (T.C12 i) (T.const T.R) &&&
      ge T.N (T.C12 (next i)) (T.const T.R) &&&
      ge T.N (T.const (3*T.R)) (T.S12 i + T.const 1)) (T.index i c e) := by
    rw [flag_and, flag_and,
      flag_ge (T.hC12 i) (T.hK _) (by intro l hl; have := bC12 i hl; unfold H; omega)
        (fun _ _ => by unfold H; omega) hj,
      flag_ge (T.hC12 (next i)) (T.hK _) (by intro l hl; have := bC12 (next i) hl; unfold H; omega)
        (fun _ _ => by unfold H; omega) hj,
      flag_ge (T.hK _) ((T.hS12 i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
        (by intro l hl; have := bC12 i hl; have := bC12 (next i) hl; unfold H; omega) hj]
    omega
  have p := valid h.1.1 hj
  have q := valid h.1.2 hj
  have hc' : c+1+e ≤ T.R := by omega
  have v := (location ok hi hc').1
  rw [flag_and, flag_ge (hh i) ((hy i (ht T i)).add (T.hK _))
    (by intro l hl; have := bh i hl; unfold H; omega)
    (by intro l hl; have := by' i (ht T i) hl; unfold H; omega) hj, vertical ok hi hc] at p
  rw [flag_and, flag_ge (hx i 1 (ht T i)) ((hy i (ht T i)).add (T.hK _))
    (by intro l hl; have := bx i 1 (ht T i) hl; unfold H; omega)
    (by intro l hl; have := by' i (ht T i) hl; unfold H; omega) hj, vertical ok hi hc,
    horizontal ok hi hc', trimH i v] at q
  unfold height at *
  constructor
  · by_contra hn; exact p ⟨m, by omega⟩
  · by_contra hn; exact q ⟨m, by omega⟩

theorem legalFlag (ok : Checked T K b) (hi : i < 3) (hu : u ≤ T.U) (hw : w ≤ T.U)
    (hce : c+e ≤ T.R) (hp : c*w+e*u ≤ T.k*u*w) :
    flag (legal12 T i u w) (T.index i c e) := by
  obtain ⟨hj,hn,hm⟩ := location ok hi hce
  have hb := ok.bounds
  have := Nat.mul_le_mul (show T.R ≤ 2047 by omega) (show w ≤ 60 by omega)
  have := Nat.mul_le_mul (show T.R ≤ 2047 by omega) (show u ≤ 60 by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul (show T.k ≤ 192 by omega)
    (show u ≤ 60 by omega)) (show w ≤ 60 by omega)
  rw [legal12, flag_ge (T.hK _) (((T.hC12 i).mul w).add ((T.hC12 (next i)).mul u))
      (fun _ _ => by unfold H; omega)
      (by intro l hl
          have := Nat.mul_le_mul (bC12 i hl) (show w ≤ 60 by omega)
          have := Nat.mul_le_mul (bC12 (next i) hl) (show u ≤ 60 by omega)
          unfold H; omega) hj,
    hn,hm,Nat.add_mul,Nat.add_mul T.R e]
  omega

theorem small (ok : Checked T K b) (hi : i < 3) (hw : 1 ≤ w) (hw' : w < T.U)
    (hu : 1 ≤ u) (hu' : u ≤ T.U)
    (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (eq : c+e+f = T.d+w) (bound : e < T.k*w)
    (hp : u = T.U ∨ c*w+e*u ≤ T.k*u*w) :
    height T i c e + addend T i c e u + K*T.h ≤
      height T (next i) e f + addend T (next i) e f w + K*w := by
  have hb := ok.bounds
  have p := ok.param
  have := Nat.mul_le_mul p.2.1 (show T.h ≤ 42 by omega)
  have := Nat.mul_le_mul p.2.1 (show w ≤ 60 by omega)
  have := Nat.mul_le_mul (show T.k ≤ 192 by omega) (show w ≤ 60 by omega)
  have hr : T.R = T.d + T.U := rfl
  have hce : c+e ≤ T.R := by omega
  obtain ⟨hj,_,hm⟩ := location ok hi hce
  have h := ok.rows i hi (w-1) (by omega)
  rw [Nat.sub_add_cancel hw, row12, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  have z := h.2.resolve_left (by omega) (u-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hu] at z
  have mask : flag (T.target12 i w &&&
      ge T.N (T.const (T.R+T.k*w)) (T.C12 (next i) + T.const 1)) (T.index i c e) := by
    rw [flag_and, flag_ge (T.hK _) ((T.hC12 (next i)).add (T.hK _))
      (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC12 (next i) hl; unfold H; omega) hj, hm]
    exact ⟨target_flag ok hi hw'.le hc he (by omega) bound.le, by omega⟩
  have q := valid z hj
  have rot : c+(T.U-w)+e+f = T.R := by omega
  have h1 : c+(T.U-w)+e ≤ T.R := by omega
  have h2 := (location ok (next_lt hi) (show e+f ≤ T.R by omega)).1
  rw [flag_and, flag_ge (((hh i).add (T.hK _)).add (ha i u))
    (((hx i (T.U-w) (ht T (next i))).add (hx i (T.U-w) (adj T (next i) w))).add (T.hK _))
    (by intro l hl; have := bh i hl; have := ba i u hl; unfold H; omega)
    (by intro l hl
        have := bx i (T.U-w) (ht T (next i)) hl
        have := bx i (T.U-w) (adj T (next i) w) hl
        unfold H; omega) hj,
    horizontal ok hi h1, horizontal ok hi h1, rotate hi rot, trimH _ h2, trimA _ _ h2] at q
  unfold height addend
  by_contra neg
  apply q
  refine ⟨?_,by omega⟩
  split
  · exact mask
  · rw [flag_and]
    exact ⟨mask,legalFlag ok hi hu' hw'.le hce (hp.resolve_left (by assumption))⟩


open Scalar
variable {T : Table} {K b i u w x y z a c r t : ℕ}

def base (T : Table) (i x y : ℕ) := height T i (min x T.R) (min y (T.R-x))
def val (T : Table) (i x y u : ℕ) :=
  base T i x y + addend T i (min x T.R) (min y (T.R-x)) (min u T.U)

theorem inside (h : x+y ≤ T.R) :
    base T i x y = height T i x y := by
  rw [base,min_eq_left (show x ≤ T.R by omega),min_eq_left (show y ≤ T.R-x by omega)]

theorem up (ok : Checked T K b) (hi : i < 3) (x y : ℕ) :
    base T i x y ≤ base T i x (y+1)+K := by
  by_cases h : x+y+1 ≤ T.R
  · rw [inside (by omega : x+y ≤ T.R),inside (by omega : x+(y+1) ≤ T.R)]
    exact (slopes ok hi h).1
  unfold base
  rw [min_eq_right (by omega : T.R-x ≤ y), min_eq_right (by omega : T.R-x ≤ y+1)]
  omega

theorem back (ok : Checked T K b) (hi : i < 3) (h : T.R ≤ x+y) :
    base T i (x+1) y ≤ base T i x y+K := by
  unfold base
  rw [min_eq_right (by omega : T.R-(x+1) ≤ y),min_eq_right (by omega : T.R-x ≤ y)]
  by_cases h' : x < T.R
  · rw [min_eq_left (by omega : x+1 ≤ T.R), min_eq_left h'.le,
      show T.R-x = T.R-(x+1)+1 by omega]
    exact (slopes ok hi (by omega : x+(T.R-(x+1))+1 ≤ T.R)).2
  rw [min_eq_right (by omega : T.R ≤ x+1),min_eq_right (by omega : T.R ≤ x),
      show T.R-(x+1) = T.R-x by omega]
  omega

theorem upMany (ok : Checked T K b) (hi : i < 3) (x : ℕ) (h : c ≤ z) :
    base T i x c ≤ base T i x z + K*(z-c) := by
  induction z, h using Nat.le_induction with
  | base => simp
  | succ z h ih =>
    rw [show z+1-c=z-c+1 by omega,Nat.mul_succ]
    have := up ok hi x z
    omega

theorem backMany (ok : Checked T K b) (hi : i < 3) (h : a ≤ x) (hy : T.R ≤ a+y ∨ a=x) :
    base T i x y ≤ base T i a y + K*(x-a) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x h ih =>
    rw [show x+1-a=x-a+1 by omega,Nat.mul_succ]
    have := back ok hi (by omega : T.R ≤ x+y)
    have := ih (by omega)
    omega

theorem large (ok : Checked T K b) (hi : i < 3) (hu : 0 < u) (hw : T.U ≤ w)
    (eq : x+y+z = T.d+w) :
    val T i x y u + K*T.h ≤ val T (next i) y z w + K*w := by
  let a := min x (T.R-y)
  let q := min y T.R
  let c := T.R-a-q
  have hr : T.R = T.d+T.U := rfl
  have tri : a+q+c = T.R := by unfold c a q;omega
  have hp := ok.param
  have h₀ := (reserve ok hi (u:=min u T.U) (by omega) (by omega) tri).1
  have h₁ := backMany ok hi (show a ≤ x by unfold a;omega)
    (show T.R ≤ a+y ∨ a=x by unfold a;omega)
  have h₂ := upMany ok (next_lt hi) y (show c ≤ z by unfold c a q;omega)
  have h₃ : base T i a y = height T i a q := by
    unfold base
    rw [min_eq_left (show a ≤ T.R by omega),show min y (T.R-a) = q by unfold q a;omega]
  have h₄ : base T (next i) y c = height T (next i) q c := by
    unfold base
    rw [min_eq_left (by unfold c q;omega : c ≤ T.R-y)]
  rw [h₃] at h₁
  rw [h₄] at h₂
  have h₅ := Nat.mul_le_mul_left K (show T.U + (x-a) + (z-c) ≤ w by unfold a c q;omega)
  rw [Nat.mul_add,Nat.mul_add] at h₅

  have h₆ : addend T i (min x T.R) (min y (T.R-x)) (min u T.U) ≤
      addend T i a q (min u T.U) := by
    by_cases small : x+y≤T.R
    · simp [a,q,min_eq_left (show x≤T.R by omega),min_eq_left (show x≤T.R-y by omega),
        min_eq_left (show y≤T.R by omega),min_eq_left (show y≤T.R-x by omega)]
    have e : min x T.R+min y (T.R-x)=T.R := by omega
    have zero := (reserve ok hi (u:=min u T.U) (by omega) (by omega)
      (show min x T.R+min y (T.R-x)+0=T.R by omega)).2 e
    omega
  unfold val
  omega

theorem move (ok : Checked T K b) (hi : i < 3) (hk : T.k=2*r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hw : 0 < w)
    (eq : x+y+z = T.d+w) (pair : x*w+y*u ≤ 2*r*u*w) :
    val T i x y u + K*T.h ≤ val T (next i) y z w + K*w := by
  by_cases h : T.U ≤ w
  · exact large ok hi hu h eq
  have hr : T.R = T.d+T.U := rfl
  have lim : y < T.k*w := hk.symm ▸ (Catalog.ceiling_spec pair hx hw).1
  unfold val
  rw [inside (by omega : x+y ≤ T.R),inside (by omega : y+z ≤ T.R),
    min_eq_left (by omega : x ≤ T.R),min_eq_left (by omega : y ≤ T.R-x),
    min_eq_left (by omega : y ≤ T.R),min_eq_left (by omega : z ≤ T.R-y),
    min_eq_left (by omega : w ≤ T.U)]
  apply small ok hi hw (by omega) (by omega) (by omega) hx hy hz eq lim
  by_cases ha : u ≤ T.U
  · right; rw [min_eq_left ha,hk];exact pair
  · left;omega

def total (T : Table) (x y u : ℕ) := val T 0 x y u + val T 1 x y u + val T 2 x y u

theorem graph (ok : Checked T K b) (hr : 2 ≤ r) (ht : 0 < t)
    (hk : T.k=2*r) (hh : T.h=t) (hd : T.d=t*(3*r-1)) :
    Claim r (t*(3*r-1)) := by
  by_contra neg
  obtain ⟨n,_,a,h,bad,_⟩ := (width_iff hr ht rfl).mp neg
  let u := excess (t*(3*r-1)) n a
  let P := fun i => (total T (a i) (a (i+1)) (u i) : ℤ)
  have per : Function.Periodic P n := by
    intro i
    unfold P u
    rw [show i+n+1=i+1+n by omega,h.pa i,h.pa (i+1),h.pu i]
  apply not_lt_of_ge _ ((Phase.deficit hr rfl h).mp bad)
  apply Hex.sum_caps (K:=↑(3*K:ℕ)) (by have := ok.param;omega) P per h.pu
  intro j
  have step (i : ℕ) (hi : i < 3) := move ok hi hk (h.live j) (h.live (j+1)) (h.live (j+2))
    (h.full j) (h.full (j+1)) (by rw [hd];exact h.eq j) (h.pair j)
  have s₀ := step 0 (by decide)
  have s₁ := step 1 (by decide)
  have s₂ := step 2 (by decide)
  simp only [next, ite_true, ite_false, Nat.reduceEqDiff, Nat.reduceAdd, hh] at s₀ s₁ s₂
  have bound : total T (a j) (a (j+1)) (u j) + (3*K)*t ≤
      total T (a (j+1)) (a (j+2)) (u (j+1)) + (3*K)*u (j+1) := by
    unfold total u
    rw [Nat.mul_assoc, Nat.mul_assoc 3 K]
    omega
  unfold P
  exact_mod_cast bound

end Broad
end E612.Odd.Table
