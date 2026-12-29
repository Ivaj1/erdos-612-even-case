import BirchRound
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

def area (v : Nat → Pt) (n : Nat) := total (fun i=>(v i).a) 0 n

theorem costSum (v : Nat → Pt) (a : Seq) (i n : Nat) :
    total (cost v a) i n=total (fun j=>(v j).a) i n+total a i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih => rw [total,total,total,ih,cost];omega

theorem spin (h : Pairs r t n v) (he : 0<e) :
    Pairs r t (n*e.toNat) v := by
  refine ⟨Nat.mul_pos h.pos (by omega),?_,h.at3⟩
  intro j
  generalize e.toNat=m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,h.pv,ih]

theorem scale (h : Pairs r t n v) (he : 0<e) (p : per n a) :
    total (cost v (roundAt a e)) 0 (n*e.toNat) =
      e * area v n + total a 0 n := by
  have ev : per n (fun i=>(v i).a):=fun i=>congrArg Pt.a (h.pv i)
  rw [costSum,laps ev,Int.toNat_of_nonneg (by omega),jump,lapsCut he p];unfold area;omega

def Fractional (r t : Int) :=
  ∀ n v a e, Pairs r t n v → 0<e → per n a → (∀ i, 0≤a i) →
  (∀ i, a i≤(2*(t*(3*r-1))-(v i).a)*e) → Slots r v a e →
  e*(r*t*n-area v n)≤total a 0 n

theorem roundWord (hr : 3≤r) (ht : t≤r+2) (h : Pairs r t n v)
    (he : 0<e) (p : per n a) (l : ∀ i, 0≤a i)
    (u : ∀ i, a i≤(2*(t*(3*r-1))-(v i).a)*e)
    (c : Slots r v a e) (d : total a 0 n<e*(r*t*n-area v n)) : Counter r t := by
  have g:=repeatBudget he p l u
  have j:=spin h he
  refine realize j g (allocate hr ht j g.nn (levels he c)) ?_
  rw [scale h he p, Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
  grind

theorem fractional (hr : 3≤r) (ht : t≤r+2) :
    ¬Counter r t ↔ Fractional r t := by
  constructor
  · intro x n v a e h he p l u c
    by_cases d : total a 0 n<e*(r*t*n-area v n)
    · exact False.elim (x (roundWord hr ht h he p l u c d))
    omega
  intro s
  apply (finite hr ht).mpr
  intro n v a h g p
  have u (i : Nat) : a i≤(2*(t*(3*r-1))-(v i).a)*1:=by have :=g.cap i;omega
  have z:=s n v a 1 h (by decide) g.pa g.nn u p
  rw [Int.one_mul, Int.mul_comm r t] at z
  rw [costSum];unfold area at z;omega

theorem nine (hr : 7≤r) : ¬Counter r 9 ↔ Fractional r 9 :=
  fractional (by omega) (by omega)

theorem twelve : ¬Counter 12 10 ↔ Fractional 12 10 :=
  fractional (by decide) (by decide)
end E612.Birch
