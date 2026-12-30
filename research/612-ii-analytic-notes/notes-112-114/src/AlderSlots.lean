import AlderRadius
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def plans (v : Seq) (l : Nat) (P : Seq) :=
  ∀ i, 0≤P i ∧ P i≤total (minus v) i (l+l) ∧
    P i+plus v (i+l)≤minus v i+P (i+1)

def gap (v : Seq) (l i n : Nat) :=
  total (minus v) i (l+n+l)-total (plus v) (i+l) n

theorem extremal (g : ∀ i n, cut v i l n l) :
    ∃ P, plans v l P ∧
    (∀ i, (∃ n, P i=gap v l i n) ∧ ∀ n, P i≤gap v l i n) ∧
    (∀ n, per n v → per n P) := by
  have get (i : Nat) : ∃ p, (∃ n, p=gap v l i n) ∧ ∀ n, p≤gap v l i n := by
    have f (x : Int) (s : ∃ n,x=gap v l i n) : 0≤x := by
      obtain ⟨n,rfl⟩:=s;have :=g i n;unfold cut at this;unfold gap;omega
    obtain ⟨p,a,b⟩:=Quoin.minInt f (c:=gap v l i 0) ⟨0,rfl⟩
    exact ⟨p,a,fun n=>b _ ⟨n,rfl⟩⟩
  let P (i : Nat) := Classical.choose (get i)
  have e (i : Nat) : (∃ n, P i=gap v l i n) ∧ ∀ n,P i≤gap v l i n :=
    Classical.choose_spec (get i)
  refine ⟨P,?_,e,?_⟩
  · intro i
    obtain ⟨k,a⟩:=(e i).1
    obtain ⟨m,b⟩:=(e (i+1)).1
    have u:=g i k
    have c:=(e i).2 0
    have j:=(e i).2 (m+1)
    unfold cut at u
    unfold gap at a b c j
    rw [show l+(m+1)+l=l+m+l+1 by omega,total,total,show i+l+1=i+1+l by omega] at j
    simp only [Nat.add_zero,total,Int.sub_zero] at c
    omega
  intro n h i
  have s (f : Seq) (p : per n f) (i k : Nat) : total f (i+n) k=total f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [total,p,show i+n+1=i+1+n by omega,ih];rfl
  have h1 : per n (minus v):=by intro j;unfold minus;rw [h]
  have h2 : per n (plus v):=by intro j;unfold plus;rw [h]
  have b (m : Nat) : gap v l (i+n) m=gap v l i m := by
    unfold gap;rw [s _ h1,show i+n+l=i+l+n by omega,s _ h2]
  obtain ⟨k,a⟩:=(e i).1
  obtain ⟨m,d⟩:=(e (i+n)).1
  have x:=(e i).2 m
  have y:=(e (i+n)).2 k
  rw [b] at d y;omega

theorem ordered {P : Seq} (g : plans v l P) (i : Nat) :
    let S:=total (minus v) 0 i
    let U:=S+P i
    S≤U ∧ U+plus v (i+l)≤total (minus v) 0 (i+1)+P (i+1) ∧
      U+plus v (i+l)≤total (minus v) 0 (i+1+(l+l)) := by
  have :=g i;have :=g (i+1)
  rw [join (minus v) 0 (i+1),join (minus v) 0 i 1]
  simp only [total,Nat.zero_add,Int.add_zero];omega

theorem upper {P : Seq} (g : plans v l P) (i n : Nat) : P i≤gap v l i n := by
  induction n generalizing i with
  | zero => simpa [gap,total] using (g i).2.1
  | succ n ih =>
    have b:=ih (i+1)
    unfold gap at *
    rw [show l+(n+1)+l=l+n+l+1 by omega,total,total,show i+l+1=i+1+l by omega]
    have :=g i;omega

theorem noProfit {P : Seq} (g : plans v l P) (h : per n v) (p : per n P) :
    total v 0 n≤0 := by
  have u (i m : Nat) :
      P i+total (plus v) (i+l) m≤total (minus v) i m+P (i+m) := by
    induction m generalizing i with
    | zero => simp [total]
    | succ m ih =>
      have :=ih (i+1)
      rw [total,total,show i+l+1=i+1+l by omega,show i+(m+1)=i+1+m by omega];have :=g i;omega
  have h2 : per n (plus v):=by intro j;unfold plus;rw [h]
  have k:=u 0 n
  rw [around h2,p] at k
  have :=ledger v 0 n;omega
end E612.Alder
