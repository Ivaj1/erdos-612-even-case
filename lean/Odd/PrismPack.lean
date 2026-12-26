import Odd.PrismCore
import Odd.JointTest

/-! Extract one lane of each comparison. The bounds are independent
of all labels and slopes supplied by the data generator. -/
namespace E612.Odd.Prism
open E612.Words Adaptive
open Joint (Spec single)
set_option maxHeartbeats 2500000

def GoodAt (a : Spec) (w : ℕ) : Prop :=
  rate a w ≤ 230 ∧ top a w ≤ 3000000 ∧ base a w ≤ 3000000 ∧
  gap a w ≤ 3000000 ∧ rim a w ≤ 5000000 ∧ pos a w ≤ 36 ∧ neg a w ≤ 16 ∧
  (w ≠ a.t →
    top a w+2*(w-a.t-18)*33423 ≤ 2*money a w+400000 ∧
    (a.t < w → 2*price a w ≤ top a w) ∧
    (both a w → w-a.t ≤ 18 ∧ top a w ≤ 2*money a w+2*price a w))

def Good (a : Spec) := ∀ z : Fin 35, GoodAt a (z.val+1)
instance (a : Spec) : Decidable (Good a) := by unfold Good GoodAt; infer_instance

variable {a : Spec} {i j k h d x n w : ℕ}

theorem columns (f : ℕ → ℕ) : Has 35 (col f) (fun i => f (i+1)) := by
  rw [col,asm,Mesh.Fast.assemble_eq 1 35 _ (fun i => f (i+1))
    (by intro i _; simp [pack])]
  rfl

theorem trigger (f : ℕ → Prop) [DecidablePred f] (hn : n < 35) (ok : f (n+1)) :
    flag (col (fun w => if f w then H else 0)) n := by
  have e := (columns (fun w => if f w then H else 0)).get
    (by intro i _; split <;> decide) hn
  rw [ite_eq_left ok] at e
  have g := congrArg (fun v => v.testBit 23) e
  simp only [dig,B,Nat.testBit_mod_two_pow, show decide (23 < 24) = true by decide,
    Bool.true_and,Nat.testBit_shiftRight,flag] at g ⊢
  exact g

theorem enabled (hn : n < 35) (diff : n+1 ≠ a.t) (act : j ≤ single a (n+1))
    (hj : j ≤ 2848) : flag (gate a j) n := by
  have markOn : flag (mark a) n := by
    have e := (columns (fun w => if w=a.t then 0 else H)).get
      (by intro i _; split <;> decide) hn
    rw [ite_eq_right diff] at e
    have g := congrArg (fun v => v.testBit 23) e
    simp only [dig,B,Nat.testBit_mod_two_pow, show decide (23 < 24) = true by decide,
      Bool.true_and,Nat.testBit_shiftRight,flag] at g ⊢
    exact g
  refine flag_and.mpr ⟨markOn,?_⟩
  apply (flag_ge (columns (fun w => min 262143 (single a w))) (Has.const 35 j)
    (by intros; unfold H;omega) (by intros; unfold H;omega) hn).mpr
  omega

theorem bound_at {m x y : ℕ} {f g : ℕ → ℕ}
    (mx : Has 35 x f) (my : Has 35 y g)
    (fx : ∀ i < 35, f i < H) (fy : ∀ i < 35, g i < H)
    (hn : n < 35) (on : flag m n)
    (chk : m &&& ge 35 x y = 0) : f n < g n := by
  by_contra! bad
  have z := flag_and.mpr ⟨on,(flag_ge mx my fx fy hn).mpr bad⟩
  simp [chk,flag] at z

theorem read (ok : Good a) (chk : band a i j k h d (lab x) = true)
    (hi : i ≤ 2848) (hj : j ≤ 2848) (hk : k ≤ 2848) (hh : h ≤ 16) (hd : d ≤ 131071)
    (hw : 1 ≤ w) (hw' : w < 36) (diff : w ≠ a.t) (act : j ≤ single a w) :
    let v := dig (lab x) (w-1)*2
    v + rate a w*(i+h) ≤ top a w + rate a w*k ∧
    base a w + neg a w*d + rate a w*(k+h) ≤ v + pos a w*d + rate a w*i + 400000 ∧
    (both a w → gap a w ≤ v ∧ v + pos a w*d ≤ rim a w) := by
  have hn : w-1 < 35 := by omega
  have on := enabled (a:=a) hn (by rwa [Nat.sub_add_cancel hw]) (by rwa [Nat.sub_add_cancel hw]) hj
  unfold band at chk
  simp only [Bool.and_eq_true,Nat.beq_eq,mul_comm 2 (lab x)] at chk
  obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := chk
  have one : Has 35 (ones 35) (fun _ => 1) := by simpa using Has.const 35 1
  have all (l : ℕ) (hl : l < 35) : GoodAt a (l+1) := ok ⟨l,hl⟩
  have b0 (l : ℕ) (hl : l < 35) := bound x (i:=l) (by omega)
  have b1 (l : ℕ) (hl : l < 35) (u : ℕ) (hu : u ≤ 2864) :
      rate a (l+1)*u ≤ 658720 := Nat.mul_le_mul (all l hl).1 hu
  have b2 (l : ℕ) (hl : l < 35) :
      pos a (l+1)*d ≤ 4718556 := Nat.mul_le_mul (all l hl).2.2.2.2.2.1 hd
  have b3 (l : ℕ) (hl : l < 35) :
      neg a (l+1)*d ≤ 2097136 := Nat.mul_le_mul (all l hl).2.2.2.2.2.2.1 hd
  have two := (Adaptive.small x).mul 2
  have pay := two.add ((columns (pos a)).mul d)
  have first := bound_at (two.add ((columns (rate a)).mul (i+h)))
    (((columns (top a)).add ((columns (rate a)).mul k)).add one)
    (by intro l hl;have := b0 l hl;have := b1 l hl (i+h) (by omega);unfold H;omega)
    (by intro l hl;have := (all l hl).2.1;have := b1 l hl k (by omega);unfold H;omega)
    hn on p
  have second := bound_at
    (((columns (base a)).add ((columns (neg a)).mul d)).add ((columns (rate a)).mul (k+h)))
    ((pay.add ((columns (rate a)).mul i)).add (Has.const 35 400001))
    (by intro l hl;have := (all l hl).2.2.1;have := b3 l hl;have := b1 l hl (k+h) (by omega);unfold H;omega)
    (by intro l hl;have := b0 l hl;have := b2 l hl;have := b1 l hl i (by omega);unfold H;omega)
    hn on q
  rw [Nat.sub_add_cancel hw] at first second
  refine ⟨by omega,by omega,?_⟩
  intro more
  have on' : flag (gate a j &&& full a) (w-1) :=
    flag_and.mpr ⟨on,trigger (both a) hn (by rwa [Nat.sub_add_cancel hw])⟩
  have third := bound_at (columns (gap a)) (two.add one)
    (by intro l hl;have := (all l hl).2.2.2.1;unfold H;omega)
    (by intro l hl;have := b0 l hl;unfold H;omega) hn on' r
  have fourth := bound_at pay ((columns (rim a)).add one)
    (by intro l hl;have := b0 l hl;have := b2 l hl;unfold H;omega)
    (by intro l hl;have := (all l hl).2.2.2.2.1;unfold H;omega) hn on' s
  rw [Nat.sub_add_cancel hw] at third fourth
  omega

end E612.Odd.Prism
