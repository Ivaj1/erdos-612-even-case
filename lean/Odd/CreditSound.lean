import Odd.CreditGrid

/-! From the boolean kernel computations to pointwise inequalities.
At u = U the input stands for every u ≥ U. -/
namespace E612.Odd.Table.Credit
open Words
set_option maxHeartbeats 1500000
variable {T : Table} {K b i j u w x y z c e f : Nat}

theorem peak (ok : Checked T K b) (hi : i < 3) (hu : 1 ≤ u) (hu' : u ≤ T.U)
    (hc : c+e ≤ T.R) : addend T i c e u ≤ b := by
  have hj := (location ok hi hc).1
  have h := ok.rows i hi (u-1) (by omega)
  rw [Nat.sub_add_cancel hu,row,Bool.and_eq_true] at h
  have z := valid h.1 hj
  have hB := ok.param
  rw [flag_ge (ha i u) (T.hK _) (by intro l hl; have := ba i u hl; unfold H; omega)
    (fun _ _ => by unfold H; omega) hj] at z
  unfold addend
  omega

theorem rim (ok : Checked T K b) (hi : i < 3) (he : c+e+f = T.R) :
    height T i c e + (b+K*T.h) ≤ height T (next i) e f + K*T.U := by
  have h := ok.boundary i hi
  simp only [walls, Bool.and_eq_true] at h
  have hj := (location ok hi (show c+e ≤ T.R by omega)).1
  have z := valid h.2 hj
  have hb := ok.bounds
  have p := ok.param
  have := Nat.mul_le_mul p.2.1 (show T.h ≤ 42 by omega)
  have := Nat.mul_le_mul p.2.1 (show T.U ≤ 60 by omega)
  rw [flag_ge ((hh i).add (T.hK _)) ((hh (next i)).add (T.hK _))
    (by intro l hl; have := bh i hl; unfold H; omega)
    (by intro l hl; have := bh (next i) hl; unfold H; omega) hj] at z
  unfold height
  rw [← rotate hi he]
  omega

theorem slopes (ok : Checked T K b) (hi : i < 3) (hc : c+e+1 ≤ T.R) :
    height T i c e ≤ height T i c (e+1)+K ∧
    height T i (c+1) e ≤ height T i c (e+1)+K := by
  have h := ok.boundary i hi
  simp only [walls, Bool.and_eq_true] at h
  obtain ⟨hj,hn,hm⟩ := location ok hi (show c+e ≤ T.R by omega)
  have hb := ok.bounds
  have hk := ok.param
  have m : flag (ge T.N (T.C i) (T.const T.R) &&&
      ge T.N (T.C (next i)) (T.const T.R) &&&
      ge T.N (T.const (3*T.R)) (T.S i + T.const 1)) (T.index i c e) := by
    rw [flag_and, flag_and,
      flag_ge (T.hC i) (T.hK _) (by intro l hl; have := bC i hl; unfold H; omega)
        (fun _ _ => by unfold H; omega) hj,
      flag_ge (T.hC (next i)) (T.hK _) (by intro l hl; have := bC (next i) hl; unfold H; omega)
        (fun _ _ => by unfold H; omega) hj,
      flag_ge (T.hK _) ((T.hS i).add (T.hK 1)) (fun _ _ => by unfold H; omega)
        (by intro l hl; have := bC i hl; have := bC (next i) hl; unfold H; omega) hj]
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
    flag (legal T i u w) (T.index i c e) := by
  obtain ⟨hj,hn,hm⟩ := location ok hi hce
  have hb := ok.bounds
  have := Nat.mul_le_mul (show T.R ≤ 700 by omega) (show w ≤ 60 by omega)
  have := Nat.mul_le_mul (show T.R ≤ 700 by omega) (show u ≤ 60 by omega)
  have := Nat.mul_le_mul (Nat.mul_le_mul (show T.k ≤ 100 by omega)
    (show u ≤ 60 by omega)) (show w ≤ 60 by omega)
  rw [legal, flag_ge (T.hK _) (((T.hC i).mul w).add ((T.hC (next i)).mul u))
      (fun _ _ => by unfold H; omega)
      (by intro l hl
          have := Nat.mul_le_mul (bC i hl) (show w ≤ 60 by omega)
          have := Nat.mul_le_mul (bC (next i) hl) (show u ≤ 60 by omega)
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
  have := Nat.mul_le_mul (show T.k ≤ 100 by omega) (show w ≤ 60 by omega)
  have hr : T.R = T.d + T.U := rfl
  have hce : c+e ≤ T.R := by omega
  obtain ⟨hj,_,hm⟩ := location ok hi hce
  have h := ok.rows i hi (w-1) (by omega)
  rw [Nat.sub_add_cancel hw, row, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  have z := h.2.resolve_left (by omega) (u-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hu] at z
  have mask : flag (T.target i w &&&
      ge T.N (T.const (T.R+T.k*w)) (T.C (next i) + T.const 1)) (T.index i c e) := by
    rw [flag_and, flag_ge (T.hK _) ((T.hC (next i)).add (T.hK _))
      (fun _ _ => by unfold H; omega)
      (by intro l hl; have := bC (next i) hl; unfold H; omega) hj, hm]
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

end E612.Odd.Table.Credit
