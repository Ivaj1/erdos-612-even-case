import Odd.CrossLimit

/-! The run data are checked by linear arithmetic on signed widths.
A strict pair margin of two units covers both rounding errors. -/
namespace E612.Odd.Cross.Limit
set_option maxHeartbeats 2600000

def Inside (r d L x y z R p q w : ℤ) :=
  0<L ∧ 0<x ∧ 0<y ∧ 0<z ∧ 0<R ∧ 0<p ∧ 0<q ∧ 0<w ∧ q≤d ∧
  L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧
  2*(L+x)<d ∧ 2*(z+R)<d ∧ x*q+y*p+2*p*q ≤ 2*r*p*q ∧ y*w+z*q+2*q*w ≤ 2*r*q*w

theorem clear_of_inside {r d p q w : ℕ} {L x y z R : ℤ}
    (h : Inside r d L x y z R p q w) :
    Clear r d L.toNat x.toNat y.toNat z.toNat R.toNat p q w := by
  obtain ⟨hl,hx,hy,hz,hR,hp,hq,hw,sm,a,b,c,l,j,s,e⟩ := h
  have one : x.toNat*q+y.toNat*p+2*p*q ≤ 2*r*p*q := by
    zify
    simpa only [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] using s
  have two : y.toNat*w+z.toNat*q+2*q*w ≤ 2*r*q*w := by
    zify
    simpa only [Int.toNat_of_nonneg hy.le,Int.toNat_of_nonneg hz.le] using e
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,one,two⟩

abbrev rank (m : ℕ) := 5000*m
abbrev degree (m : ℕ) := 9*(3*rank m-1)

def cut (m x : ℕ) := x*m-5

def Segment (A B C D N p q w : ℕ) :=
  ∀ m : ℤ, 0 < m →
    let X := fun i : ℤ => A*m-5+i*(w-(q:ℤ))
    let Z := fun i : ℤ => B*m-5+i*(q-(p:ℤ))
    X (N*m) = C*m-5 ∧ Z (N*m) = D*m-5 ∧
    ∀ i : ℤ, 0 ≤ i → i < N*m →
      Inside (5000*m) (135000*m-9) (Z i) (X i)
       (135000*m-9+p-X i-Z i) (Z (i+1)) (X (i+1)) p q w

theorem track {m : ℕ} {F : ℕ → ℕ → ℚ} (hm : 0 < m) (test : Test (rank m) (degree m) F)
    {A B C D N p q w : ℕ} (seg : Segment A B C D N p q w) :
    diff F (cut m C) (cut m D) - diff F (cut m A) (cut m B) ≤
      ((N*m:ℕ):ℚ)*(4*((rank m:ℚ)+1)*cost (rank m) 9 p q w) := by
  let X := fun i : ℤ => A*(m:ℤ)-5+i*(w-(q:ℤ))
  let Z := fun i : ℤ => B*(m:ℤ)-5+i*(q-(p:ℤ))
  obtain ⟨xc,zd,ok⟩ := seg m (by omega)
  have hc : X ((N:ℤ)*m) = C*(m:ℤ)-5 := xc
  have hd : Z ((N:ℤ)*m) = D*(m:ℤ)-5 := zd
  have f := span (show 2 ≤ rank m by unfold rank;omega) test
    (fun i => (X i).toNat) (fun i => (Z i).toNat) (N*m) p q w (by
      intro i hi
      have hh := ok i (by omega) (by exact_mod_cast hi)
      rw [show (135000:ℤ)*m-9=degree m by unfold degree rank;omega,
        show (5000:ℤ)*m=rank m by unfold rank;omega] at hh
      refine ⟨(degree m+(p:ℤ)-X i-Z i).toNat,?_⟩
      simp only [Nat.cast_add,Nat.cast_one]
      exact clear_of_inside hh)
  have cn (a : ℕ) : (a*(m:ℤ)-5).toNat = cut m a := by
    unfold cut;rw [← Nat.cast_mul];omega
  simp only [Nat.cast_mul,hc,hd,Nat.cast_zero,cn] at f
  rw [show (X 0).toNat=cut m A by simp only [X,zero_mul,add_zero,cn],
      show (Z 0).toNat=cut m B by simp only [Z,zero_mul,add_zero,cn]] at f
  simpa only [Nat.cast_mul] using f
end E612.Odd.Cross.Limit
