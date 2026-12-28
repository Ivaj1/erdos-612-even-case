import Runs
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

def offset (r H : Int) := max 0 (H-r)

theorem adjustable {H : Int} (s : Word r a u) (h : Stretch r a i k H) (cap : H≤2*r) :
    12*(k:Int)-offset r H-40≤rent u i (3*k+1) := by
  have := s.hr
  have e : 0≤offset r H := by unfold offset;omega
  cases k with
  | zero => have := normal s h cap; omega
  | succ k =>
    cases k with
    | zero => have := normal s h cap;omega
    | succ k =>
      have t := deep (e:=offset r H+9) (b:=26) s h cap (.inl (by omega)) (by omega)
        (by unfold offset;omega)
      rw [show k+2=k+1+1 by omega] at t
      omega

def payment (r H : Int) (l : Nat) :=
  max (4*(l:Int)-32) (if H≤r then 54*(l:Int)-172 else 48*(l:Int)-4*offset r H-160)

theorem cash {H : Int} (s : Word r a u) (h : Stretch r a i k H) (cap : H≤2*r) :
    payment r H k ≤ 4*rent u i (3*k+1) := by
  have := normal s h cap
  have := adjustable s h cap
  unfold payment
  split
  · next b => have := narrow s h b; omega
  omega

def credit (r : Int) (a : Ledger.Seq) (i m : Nat) (b : Int) : Prop :=
  b≤ -32 ∨
  (∃ v : Int, b≤4*v ∧ (v-twist a i (m+4))%3=0 ∧
    4*((3*r-1)*(v-3)+twist a i (m+4)) < room r a i (m+4)) ∨
  (∃ H l, m+4=3*l+1 ∧ H≤2*r ∧ Stretch r a i l H ∧ b≤payment r H l)

theorem gapPaid {b : Int} (s : Word r a u) (h : Hole r a i m) (g : credit r a i m b) :
    b ≤ 4*rent u i (m+4) := by
  rcases g with c|⟨v,r1,r2,r3⟩|⟨H,l,len,cap,z,d⟩
  · have := eight s h; omega
  · have := rounded s h v r2 r3;omega
  · rw [len];exact Int.le_trans d (cash s z cap)

def minimum (r : Int) (a u : Ledger.Seq) (i k : Nat) (b : Int) : Prop :=
  b≤ -7*(r-1) ∨ (b≤0 ∧ light u i k) ∨
  (∃ s : Scale r, tax s (a (i+1)) (a i)+tax s (a (i+3*k)) (a (i+3*k+1))≤ -4*s.M*b) ∨
  (∃ d : Int, b≤4*d ∧ (d-twist a i (3*k))%3=0 ∧
    ∃ s : Scale r, tax s (a (i+1)) (a i)+tax s (a (i+3*k)) (a (i+3*k+1))< -16*s.M*(d-3))

theorem crop {b : Int} (w : Word r a u) (h : chain r a i k) (g : minimum r a u i k b) :
    b≤4*rent u i (3*k) := by
  rcases g with c|⟨e,f⟩|⟨s,p⟩|⟨d,v,t,s,p⟩
  · exact Int.le_trans c (component w h)
  · have := clear f;omega
  · have h1 := pay s w h
    apply Int.le_of_mul_le_mul_left _ (show 0<4*s.M by have := s.pos;omega)
    grind
  have hm := congruent w i (3*k)
  have h1 := pay s w h
  by_cases q : rent u i (3*k)≤d-3
  · have := Int.mul_le_mul_of_nonneg_left q (show 0≤16*s.M by have := s.pos;omega)
    grind
  omega

theorem assembled (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : HalfCore.per n a) (c : HalfCore.per n u)
    (F : Ledger.Seq) (fp : HalfCore.per n F)
    (check : ∀ i k m, span k m≤n → Block r a i k m → fresh r a i →
      ∃ b e, minimum r a u i k b ∧ credit r a (i+3*k) m e ∧ F (i+span k m)-F i ≤ b+e) :
    9*r*n≤HalfCore.total a 0 n := by
  by_cases z : HalfCore.total a 0 n<9*r*n
  · have w := Balance.fromPhysical hr ha hu tr cc
    obtain ⟨i,k,m,b,h,pre,f⟩ := findBlock hr ha hu tr cc d c F fp z
    obtain ⟨v,t,g,j,y⟩ := check i k m b h pre
    have := crop w h.stalk g
    have := gapPaid w h.gap j
    unfold span at *
    rw [splice] at f
    omega
  omega

theorem generous (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (d : HalfCore.per n a) (c : HalfCore.per n u)
    (h : ∀ i m, m+4≤n → Hole r a i m →
      ∃ H l, m+4=3*l+1 ∧ H≤2*r ∧ Stretch r a i l H ∧
      (7*r+153+4*offset r H≤48*(l:Int) ∨ H≤r ∧ 7*r+165≤54*(l:Int))) :
    9*r*n≤HalfCore.total a 0 n := by
  apply assembled hr ha hu tr cc d c (fun _ => 0) (by intro i;rfl)
  intro i k m sz g _
  obtain ⟨H,l,b,e,v,t⟩ := h _ _ (by unfold span at sz;omega) g.gap
  refine ⟨-7*(r-1),7*(r-1),.inl (by omega),.inr (.inr ⟨H,l,b,e,v,?_⟩),by omega⟩
  unfold payment
  split
  · next p =>
    by_cases big : 7*r+165≤54*(l:Int)
    · omega
    have x : 0≤offset r H := by unfold offset;omega
    have y : 2≤l := by omega
    omega
  omega
end E612.Spacing
