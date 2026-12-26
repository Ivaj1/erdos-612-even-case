import Odd.ChamberStep

/-! Three tests suffice for all ranks. A ray travels inside one weak-order
region on each cut. Evaluating a plane gives an affine function and its
product by the weight is quadratic. The plane used at the target rank
can be chosen *after* proving the polynomial identity. -/
namespace E612.Odd.Chamber
open Port
set_option maxHeartbeats 4600000

def rows (l : List Ray) (n : ℕ) := l.map (·.row n)
def Quad (f : ℕ → ℝ) := ∃ a b c : ℝ, ∀ n : ℕ, f n = a+n*b+(n:ℝ)^2*c

theorem Quad.sum {f g : ℕ → ℝ} (u : Quad f) (v : Quad g) :
    Quad (fun n => f n+g n) := by
  obtain ⟨a,b,c,h⟩ := u
  obtain ⟨d,e,j,k⟩ := v
  exact ⟨a+d,b+e,c+j, fun n => by simp only [h,k];ring⟩

theorem Quad.fixed {f : ℕ → ℝ} (u : Quad f) (h : f 1=f 0) (k : f 2=f 0) (n : ℕ) :
    f n=f 0 := by
  obtain ⟨a,b,c,g⟩ := u
  rw [g,g] at h k ⊢
  norm_num at h k
  have b0 : b=0 := by linarith
  have c0 : c=0 := by linarith
  simp [b0,c0]

def transfer (r t : ℕ) (M : Model) (e : Row) : ℝ :=
  value r t M e.a e.b - value r t M e.b e.c + value r t M e.c e.b - value r t M e.b e.a

theorem line (M : Model) {x y i j r t : ℕ}
    (s : steady ((x:ℤ)-↑(r*t)) ((y:ℤ)-↑(r*t)) ((i:ℤ)-t) ((j:ℤ)-t))
    (p q : ℕ) : ∃ a b : ℝ, ∀ n : ℕ,
    value (r+n) t M (x+n*i,p) (y+n*j,q) = a+n*b := by
  let f := M (key r t (x,p) (y,q))
  refine ⟨f.c+f.u*x+f.v*y,f.u*i+f.v*j,fun n => ?_⟩
  simp only [value,same_key s n p q,Nat.cast_add,Nat.cast_mul,f]
  ring

theorem ray_cost (M : Model) {r t : ℕ} {u : Ray} (s : stays r t u) :
    Quad (fun n => ((u.row n).weight:ℝ) * transfer (r+n) t M (u.row n)) := by
  obtain ⟨a,b,c,d⟩ := s
  obtain ⟨a₀,a₁,A⟩ := line M a u.p u.q
  obtain ⟨b₀,b₁,B⟩ := line M b u.q u.w
  obtain ⟨c₀,c₁,C⟩ := line M c u.w u.q
  obtain ⟨d₀,d₁,D⟩ := line M d u.q u.p
  let x := a₀-b₀+c₀-d₀
  let y := a₁-b₁+c₁-d₁
  refine ⟨u.weight*x,u.slope*x+u.weight*y,u.slope*y,fun n => ?_⟩
  simp only [Ray.row,transfer,A,B,C,D,Nat.cast_add,Nat.cast_mul,x,y]
  ring

theorem cost (M : Model) (r t : ℕ) (e : Row) (l : List Row) :
    total M (accounts r t (e::l)) =
      e.weight*transfer r t M e + total M (accounts r t l) := by
  simp only [accounts,post,added,Int.cast_neg,Int.cast_natCast,transfer,value]
  ring

theorem polynomial (M : Model) {r t : ℕ} {l : List Ray} (s : ∀ u ∈ l, stays r t u) :
    Quad (fun n => total M (accounts (r+n) t (rows l n))) := by
  induction l with
  | nil => exact ⟨0,0,0,by simp [rows,accounts,total]⟩
  | cons u l ih =>
    have g := (ray_cost M (s u (by simp))).sum (ih (fun e h => s e (by simp [h])))
    simp only [rows,List.map_cons,cost] at g ⊢
    exact g

theorem masses (r t : ℕ) (l : List Ray) :
    Quad (fun n => (mass (r+n) t (rows l n):ℝ)) := by
  induction l with
  | nil => exact ⟨0,0,0,by simp [rows,mass]⟩
  | cons u l ih =>
    have m : Quad (fun n => ((u.row n).weight:ℝ)*((u.row n).b.1-↑((r+n)*t):ℝ)) := by
      let y := (u.y:ℝ)-r*t
      let j := (u.j:ℝ)-t
      refine ⟨u.weight*y,u.slope*y+u.weight*j,u.slope*j,fun n => ?_⟩
      simp only [Ray.row,y,j,Nat.cast_add,Nat.cast_mul]
      ring
    simp only [rows,List.map_cons,mass,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    exact m.sum ih

/- The index affects performance only. Even a collision cannot cancel
different keys, since a leaf uses the original full comparison. -/
inductive Box where
  | leaf : Ledger → Box
  | branch : Box → Box → Box

def digit : Ordering → ℕ
  | .lt => 1
  | .eq => 0
  | .gt => 2

def index (k : Key) :=
  83*k.p+47*k.q+17*digit k.x+103*digit k.y+7*digit k.z+
  71*digit k.xy+31*digit k.xz+53*digit k.yz

def Box.start : ℕ → Box
  | 0 => .leaf []
  | n+1 => .branch (start n) (start n)

def Box.amount (M : Model) : Box → ℝ
  | .leaf l => total M l
  | .branch a b => amount M a + amount M b

def Box.clear : Box → Bool
  | .leaf l => clears l
  | .branch a b => a.clear && b.clear

def Box.put (k : Key) (m : ℤ) (x y : ℕ) (i : ℕ) : Box → Box
  | .leaf l => .leaf (add k m x y l)
  | .branch a b => if i%2=0 then .branch (put k m x y (i/2) a) b
      else .branch a (put k m x y (i/2) b)

theorem Box.put_amount (M : Model) (k : Key) (m : ℤ) (x y i : ℕ) (v : Box) :
    (v.put k m x y i).amount M =
    m*((M k).c+(M k).u*x+(M k).v*y) + v.amount M := by
  induction v generalizing i with
  | leaf l => exact added M k m x y l
  | branch a b left right =>
    rw [put]
    split
    · rw [amount,left,amount];ring
    · rw [amount,right,amount];ring

theorem Box.cleared (M : Model) (v : Box) (ok : v.clear = true) : v.amount M = 0 := by
  induction v with
  | leaf l => exact zero M l ok
  | branch a b left right =>
    simp only [clear,Bool.and_eq_true] at ok
    rw [amount,left ok.1,right ok.2,add_zero]

theorem Box.init (M : Model) (n : ℕ) : (start n).amount M = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start,amount,ih,add_zero]

def enter (H t : ℕ) (a b : Letter) (m : ℤ) (v : Box) :=
  let k := key H t a b
  v.put k m a.1 b.1 (index k)

def tally (H t : ℕ) : List Row → Box
  | [] => Box.start 8
  | e::l =>
    let m := (e.weight : ℤ)
    enter H t e.a e.b m (enter H t e.b e.c (-m)
       (enter H t e.c e.b m (enter H t e.b e.a (-m) (tally H t l))))

theorem tallied (M : Model) (H t : ℕ) (l : List Row)
    (ok : (tally H t l).clear = true) : total M (accounts H t l) = 0 := by
  have h : total M (accounts H t l) = (tally H t l).amount M := by
    clear ok
    induction l with
    | nil => exact (Box.init M 8).symm
    | cons e l ih =>
      simp only [accounts,post,added,tally,enter,Box.put_amount,ih]
  exact h.trans (Box.cleared M _ ok)

def net (r t : ℕ) (l : List Ray) (n : ℕ) := mass (r+n) t (rows l n)

def checked (r t : ℕ) (l : List Ray) :=
  l.all (fun u => decide (sane r t u ∧ stays r t u)) &&
  decide (net r t l 0 < 0 ∧ net r t l 1 = net r t l 0 ∧ net r t l 2 = net r t l 0) &&
  (List.range 3).all (fun n => (tally (r+n) t (rows l n)).clear)

theorem uniform {r t : ℕ} {l : List Ray} (ok : checked r t l = true) (n : ℕ)
    {P : Rate} (h : Port.Good (r+n) (r+n) t P) (M : Model) :
    ¬matchesOn (r+n) t (rows l n) P M := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  obtain ⟨⟨u,b,c,d⟩,k⟩ := ok
  have e (i : ℕ) (g : i<3) := tallied M _ _ _ (k i g)
  have m := polynomial M (l:=l) (r:=r) (t:=t) (fun a p => (u a p).2)
  have v := m.fixed ((e 1 (by decide)).trans (e 0 (by decide)).symm)
    ((e 2 (by decide)).trans (e 0 (by decide)).symm) n
  have w := v.trans (e 0 (by decide))
  have a : legal (r+n) (r+n) t (rows l n) = true := by
    simp only [legal,List.all_eq_true,rows,List.mem_map,decide_eq_true_eq]
    rintro _ ⟨x,p,rfl⟩
    exact safe (u x p).1 n
  have q : Quad (fun i => (net r t l i:ℝ)) := masses r t l
  have neg : (net r t l n:ℝ) < 0 := by
    rw [q.fixed (by rw [c]) (by rw [d]) n]
    exact_mod_cast b
  intro agree
  have bad := charge h a agree
  rw [w] at bad
  unfold net at neg
  linarith

end E612.Odd.Chamber
