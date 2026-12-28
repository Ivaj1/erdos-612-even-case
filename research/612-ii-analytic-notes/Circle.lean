import Arc
/-! A signed cyclic inequality for all multipliers in a quadratic degree range.
The conclusion retains even the negative summands at the specified centers. -/
namespace E612.Alternating
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
open scoped Classical

def per (n : Nat) (f : Seq) := ∀ i, f (i+n)=f i
variable {r d t M : Int} {a u b g v : Seq} {i n k : Nat}

theorem periodMul (p : per n u) (i k : Nat) : u (i+n*k)=u i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,p,ih]

theorem around (p : per n v) (i : Nat) : total v i n = total v 0 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have w := join v i n 1
    simp only [total,p i] at w
    omega

theorem laps (p : per n v) (i k : Nat) :
    total v i (n*k) = k*total v 0 n := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ,join,ih,around p (i+n*k),show ((k+1:Nat):Int)=(k:Int)+1 by omega]
    grind

theorem cyclic (s : Line r d M a u b g v) (p : per n v) (q : per n b) :
    total v 0 n≤0 := by
  have existsLow : ∃ i, b i≤0 := by
    by_cases l : b 0≤0
    · exact ⟨0,l⟩
    exact ⟨1, Int.le_of_lt ((adjacent s 0).1 (by omega))⟩
  obtain ⟨i,l⟩ := existsLow
  let k := (-v i).toNat+1
  have h := interval (n:=n*k) s l (by rw [periodMul q]; exact l)
  rw [join,laps p,total,total,periodMul p] at h
  by_cases w : 0<total v 0 n
  · have := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤total v 0 n-1 by omega)
    rw [Int.mul_sub,Int.mul_one] at this
    unfold k at *
    omega
  omega

theorem common (u : Seq) (h : ∀ i, 0<u i) (n : Nat) :
    ∃ M : Int, 0<M ∧ ∀ i, i<n → u i ∣ M := by
  induction n with
  | zero => exact ⟨1,by decide,by omega⟩
  | succ n ih =>
    obtain ⟨m,pos,z⟩ := ih
    refine ⟨m*u n,Int.mul_pos pos (h n),?_⟩
    intro i b
    by_cases e : i=n
    · subst i; exact ⟨m,Int.mul_comm _ _⟩
    obtain ⟨q,v⟩ := z i (by omega)
    exact ⟨q*u n, by rw [v,Int.mul_assoc]⟩

theorem denom (p : per n u) (pos : 0<n) (h : ∀ i, 0<u i) (b : Seq) :
    ∃ M : Int, ∃ g : Seq, 0<M ∧ ∀ i, u i*g i=M*b i := by
  obtain ⟨m,y,z⟩ := common u h n
  refine ⟨m,fun i => (m / u i)*b i, y,?_⟩
  intro i
  have e := periodMul p (i%n) (i/n)
  rw [Nat.mod_add_div] at e
  have w := z (i%n) (Nat.mod_lt i pos)
  rw [←e] at w
  rw [← Int.mul_assoc,Int.mul_ediv_cancel' w]

structure Scalar (r d : Int) (n : Nat) (a u : Seq) : Prop where
  hr : 2≤r
  hd : d≤2*r*r+3*r
  pos : 0<n
  pa : per n a
  pu : per n u
  hu : ∀ i, 0<u i
  triple : ∀ i, a i+a (i+1)+a (i+2)=d+u (i+1)
  pair : ∀ i, a i*u (i+1)+a (i+1)*u i≤2*r*u i*u (i+1)

def bal (r : Int) (a u : Seq) (i : Nat) := a i-r*u i

noncomputable def charge (r : Int) (a u : Seq) (i : Nat) :=
  if r*u (i+1)<a (i+1) ∧ u i+u (i+2)≤u (i+1) then
    bal r a u i+bal r a u (i+1)+bal r a u (i+2)
  else 0

theorem toLine (s : Scalar r d n a u) :
    ∃ M : Int, ∃ g : Seq, Line r d M (fun i => a (i+1)) (fun i => u (i+1))
      (fun i => bal r a u (i+1)) g (fun i => bal r a u (i+1)-charge r a u i) := by
  obtain ⟨M,g,p,eq⟩ := denom s.pu s.pos s.hu (bal r a u)
  refine ⟨M,fun i => g (i+1), s.hr,s.hd,p,fun _ => s.hu _,fun _ => rfl,
    fun i => s.triple (i+1),fun i => eq (i+1),?_,?_,?_⟩
  · intro i
    have t := s.pair (i+1)
    have v := eq (i+1)
    have w := eq (i+1+1)
    have e := Int.mul_nonneg (Int.le_of_lt p)
      (show 0≤2*r*u (i+1)*u (i+1+1)-
        (a (i+1)*u (i+1+1)+a (i+1+1)*u (i+1)) by omega)
    have v' := congrArg (fun x => x*u (i+1+1)) v
    have w' := congrArg (fun x => x*u (i+1)) w
    by_cases q : 0<g (i+1)+g (i+1+1)
    · have := Int.mul_pos (Int.mul_pos (s.hu (i+1)) (s.hu (i+1+1))) q
      unfold bal at v w v' w'
      grind
    omega
  · intro i h
    unfold charge bal at *
    rw [ite_eq_right (by omega)]
    omega
  · intro i h
    unfold charge bal at *
    have q : r*u (i+1+1)<a (i+1+1) := by omega
    simp only [q,true_and]

theorem calcTotal (s : Scalar r d n a u) (hd : d=t*(3*r-1)) :
    total (bal r a u) 0 n=(3*r-1)*(r*t*n-total a 0 n) := by
  have aux (i : Nat) : total (bal r a u) 0 i=total a 0 i-r*total u 0 i ∧
      total a 0 i+total a 1 i+total a 2 i=(i:Int)*d+total u 1 i := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [join,join,join,join,join,join,show ((i+1:Nat):Int)=(i:Int)+1 by omega]
      simp only [total,Nat.zero_add,Int.add_zero,bal]
      have h := s.triple i
      rw [show 1+i=i+1 by omega,show 2+i=i+2 by omega]
      grind
  have w := aux n
  rw [around s.pa 1,around s.pa 2,around s.pu 1,hd] at w
  have := congrArg (fun x => r*x) w.2
  grind

theorem compression (s : Scalar r d n a u) (hd : d=t*(3*r-1)) :
    (3*r-1)*(r*t*n-total a 0 n) ≤ total (charge r a u) 0 n := by
  obtain ⟨M,g,h⟩ := toLine s
  have p (i j : Nat) : a (i+n+j)=a (i+j) := by rw [show i+n+j=i+j+n by omega,s.pa]
  have q (i j : Nat) : u (i+n+j)=u (i+j) := by rw [show i+n+j=i+j+n by omega,s.pu]
  have bp : per n (bal r a u) := by intro i; unfold bal; rw [s.pa,s.pu]
  have w := cyclic (n:=n) h (by intro i; simp only [charge,bal,p,q,s.pa i,s.pu i])
    (by intro i; simp only [bal,p,q])
  have aux (i j : Nat) : total (fun l => bal r a u (l+1)-charge r a u l) i j =
      total (bal r a u) (i+1) j-total (charge r a u) i j := by
    induction j generalizing i with
    | zero => simp [total]
    | succ j ih => rw [total,total,total,ih]; omega
  rw [aux,around bp,calcTotal s hd] at w
  omega
end E612.Alternating
