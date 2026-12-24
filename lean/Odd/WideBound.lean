import Odd.WideAverage

/-! A bound on the translated potential, followed by telescoping over
the BFS layers as in MeshBound, with the new potential and scale. -/
namespace E612.Odd.Mesh.Wide
open Grid Finset
variable {p : Params} {r : ℕ} {T : Chart p}

def allowance (p : Params) (r : ℕ) :=
  (9*p.t*r+3*p.h)*16777215 + 3*p.n*p.budget

theorem convex {m u v w a b c : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eq : u+v+w=m)
    (ha : 0 ≤ a ∧ a ≤ 16777215) (hb : 0 ≤ b ∧ b ≤ 16777215) (hc : 0 ≤ c ∧ c ≤ 16777215) :
    0 ≤ u*a+v*b+w*c ∧ u*a+v*b+w*c ≤ m*16777215 := by
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1)) (mul_nonneg hw hc.1)
  · rw [← eq,add_mul,add_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha.2 hu)
      (mul_le_mul_of_nonneg_left hb.2 hv)) (mul_le_mul_of_nonneg_left hc.2 hw)

def limit (p : Params) (r : ℕ) := 3*Wide.count p*allowance p r

theorem single_bound (T : Chart p) (hp : Safe p) (hr : p.rank ≤ r)
    (c e u : ℕ) (a b : ℤ) (i : ℕ) :
    0 ≤ shifted T r c e u a b i ∧ shifted T r c e u a b i ≤ allowance p r := by
  let x := trans p c a i
  let y := trans p e b i
  let m := unit p r
  have hm : 0 < m := unit_pos hp.1 hr
  have hx := rem hm x
  have hy := rem hm y
  have hv : 0 ≤ height T.P m x y ∧ height T.P m x y ≤ m*16777215 := by
    unfold Grid.height Grid.patch
    split <;> exact Wide.convex (by omega) (by omega) (by omega) (by omega)
      (T.P_bounds _ _) (T.P_bounds _ _) (T.P_bounds _ _)
  have h := T.G_bounds (x/m) (idx m x y) (min (p.cap:ℤ) u)
  have hn : (0:ℤ) ≤ 3*p.n := by positivity
  constructor
  · exact add_nonneg hv.1 (mul_nonneg hn h.1)
  · unfold allowance
    push_cast
    exact add_le_add hv.2 (mul_le_mul_of_nonneg_left h.2 hn)

theorem block_bound (T : Chart p) (hp : Safe p) (hr : p.rank ≤ r)
    (c e u : ℕ) (a b : ℤ) :
    0 ≤ block T r c e u a b ∧ block T r c e u a b ≤ (Wide.count p:ℤ)*allowance p r := by
  constructor
  · exact sum_nonneg (fun i _ => (single_bound T hp hr c e u a b i).1)
  · have hh := sum_le_sum (s:=range (Wide.count p)) (fun i _ => (single_bound T hp hr c e u a b i).2)
    simpa only [block,sum_const,card_range,nsmul_eq_mul] using hh

theorem bounded (T : Chart p) (hp : Safe p) (hr : p.rank ≤ r) (c e u : ℕ) :
    0 ≤ total T r c e u ∧ total T r c e u ≤ limit p r := by
  have h₀ := block_bound T hp hr c e u 1 1
  have h₁ := block_bound T hp hr c e u 1 (-2)
  have h₂ := block_bound T hp hr c e u (-2) 1
  unfold total limit
  push_cast
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
theorem claim (ok : Local T) (hp : Safe p) (hr : p.rank ≤ r) :
    Claim r (p.t*(3*r-1)) := by
  have hr₂ := hp.1.2.1
  have ht := hp.1.2.2.1
  have hn₀ := hp.1.1.1
  have hd := hp.1.2.2.2.1
  let d := p.t*(3*r-1)
  let K := 3*Wide.factor p
  have hK : 0 < K := by
    have hc : 0 < Wide.count p := by unfold Wide.count cost; omega
    unfold K Wide.factor
    positivity
  have bal : d+p.t = 3*(r*p.t) := by
    unfold d
    calc
      _ = p.t*((3*r-1)+1) := by rw [Nat.mul_succ]
      _ = 3*(r*p.t) := by rw [show 3*r-1+1=3*r by omega]; ring
  let B := limit p r + p.t + r*p.t
  have count : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.CliqueFree (2*r+1) → G.minDegree = d →
      r*p.t*G.diam ≤ Fintype.card V + B := by
    intro V _ H _ hc hcl hδ
    obtain ⟨n,s,_,hn,hl,hS,hP⟩ := exists_layers_first H hc hcl
      (fun v => hδ ▸ H.minDegree_le_degree v)
    have positive : ∀ i ≤ H.diam, 1 ≤ n i := fun i hi => (hl i hi).1.trans (hl i hi).2.2
    generalize H.diam = D at *
    cases D with
    | zero => simp
    | succ L =>
      let A := fun i => n i + n (i+1) + n (i+2)
      let u := fun i => A i - d
      let q := fun i => total T r (n (i+1)) (n (i+2)) (u i)
      have hu : ∀ i < L, 1 ≤ u i ∧ A i = d + u i ∧ n (i+1) ≤ s (i+1)*u i := by
        intro i hi
        exact E612.Table.excess (hl (i+1) (by omega)).1 (positive _ (by omega)) (hS i)
      have pref : ∀ i < L, K*(↑(3*(r*p.t)*(i+1) : ℕ):ℤ) ≤
          K*(↑(∑ j ∈ range (i+1), A j):ℤ) + q i + K*p.t := by
        intro i
        induction i with
        | zero =>
          intro hi
          have h₀ := (hu 0 hi).2.1
          have hq : 0 ≤ q 0 := (bounded T hp hr _ _ _).1
          rw [sum_range_succ,sum_range_zero,zero_add (A 0),Nat.mul_one]
          have e := mul_le_mul_of_nonneg_left
            (show (↑(3*(r*p.t):ℕ):ℤ) ≤ A 0+(p.t:ℤ) by omega) hK.le
          linarith only [e,hq]
        | succ i ih =>
          intro hi
          obtain ⟨ha,ea,sa⟩ := hu i (by omega)
          obtain ⟨hb,eb,sb⟩ := hu (i+1) hi
          have hi' := hl (i+1) (by omega)
          have hj' := hl (i+2) (by omega)
          have pair := E612.Table.joint hi'.1 hj'.1 ea eb (hP i)
          have inc : q i + K*p.t ≤ q (i+1) + K*(↑(u (i+1)) : ℤ) :=
            step ok hp hr
              ha hb (sb.trans (Nat.mul_le_mul_right _ hj'.2.1)) (weighted sa sb pair) eb
          have prev := ih (by omega)
          rw [sum_range_succ _ (i+1),Nat.mul_succ _ (i+1),Int.natCast_add,Int.natCast_add]
          have e := congrArg (fun x : ℤ => K*x)
            (show (↑(3*(r*p.t):ℕ):ℤ) + u (i+1) = A (i+1)+(p.t:ℤ) by omega)
          linarith only [e,prev,inc]
      have total : 3*(r*p.t)*L ≤ (∑ j ∈ range L, A j) + limit p r + p.t := by
        cases L with
        | zero => simp
        | succ i =>
          have he := pref i (by omega)
          have hq : q i ≤ limit p r := (bounded T hp hr _ _ _).2
          have ha : q i ≤ K*(limit p r:ℤ) :=
            hq.trans (le_mul_of_one_le_left (by positivity) (by omega))
          apply Int.ofNat_le.mp
          apply le_of_mul_le_mul_left _ hK
          rw [Int.natCast_add,Int.natCast_add]
          linarith only [he,ha]
      have sum := Table.triple_sum n L
      change (∑ i ∈ range (L+2), n i) ≤ Fintype.card V at hn
      unfold A at total
      rw [Nat.mul_assoc] at total
      rw [Nat.mul_succ]
      unfold B
      omega
  have hrt : 2 ≤ r := by omega
  have hpos : (0:ℝ) < ↑(r*p.t:ℕ) := by exact_mod_cast (Nat.mul_pos (by omega : 0 < r) ht)
  refine ⟨(B:ℝ)/↑(r*p.t:ℕ),?_⟩
  intro V _ H _ hc hcl hδ
  rw [E612.Odd.factor hrt ht,← add_div,le_div_iff₀ hpos,mul_comm]
  exact_mod_cast count V H hc hcl hδ

end E612.Odd.Mesh.Wide
