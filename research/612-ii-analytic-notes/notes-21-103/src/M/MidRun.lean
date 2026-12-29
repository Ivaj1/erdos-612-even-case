import MidChain
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


variable {P : Price} {K C D c v : Int}

def skew (P : Price) (x L : Int) := P x L-P L x

theorem oddBound (s : small r K P) (a : Jump r L x y z R p q w)
    (h : p+q+w≤28) : skew P R z-skew P x L ≤ 2*K*(p+q+w-27) := by
  have := s a h
  have := s (undo a) (by omega)
  unfold skew;grind

-- Stronger than pair constraints. v is a lower bound for the previous lateral excess.
def safe (r v x L p q w : Int) : Prop :=
  let y := 27*r-9+p-x-L
  let R := x+w-q
  let z := L+q-p
  Jump r L x y z R p q w ∧ v≤w ∧ 1≤v ∧
    v*(x+p-1)+p*(L+v-1)≤2*r*v*p ∧
    q*(x+p-1)+p*(y+q-1)≤2*r*q*p ∧
    q*(z+w-1)+w*(y+q-1)≤2*r*q*w

def run (r v p q w n x L C D : Int) : Prop :=
  0≤n ∧ p+q+w≤28 ∧ C=x-n*(q-w) ∧ D=L+n*(q-p) ∧
  ∀ i : Int, 0≤i → i<n → safe r v (x-i*(q-w)) (L+i*(q-p)) p q w

theorem series (s : small r K P) (b : run r v p q w n x L C D) :
    skew P C D-skew P x L ≤ 2*K*n*(p+q+w-27) := by
  obtain ⟨hn,e,rfl,rfl,o⟩ := b
  suffices a : ∀ m : Nat, (m:Int)≤n →
      skew P (x-m*(q-w)) (L+m*(q-p))-skew P x L ≤ 2*K*m*(p+q+w-27) by
    simpa only [Int.toNat_of_nonneg hn] using a n.toNat (by omega)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro l
    have b := ih (by omega)
    have h := oddBound s (o m (by omega) (by omega)).1 e
    rw [Int.natCast_succ];grind

def zone (r k c : Int) : Prop :=
  1≤k ∧ 10000*k≤r ∧ 7*r≤70407*k-214 ∧ 25*c≤27*(r-10000*k) ∧
    27*(r-10000*k)<25*c+25

theorem existsZone (h : 1730000≤r) : ∃ k c, zone r k c := by
  refine ⟨r/10000,(27*(r-10000*(r/10000)))/25,?_⟩
  unfold zone;omega
end E612.Mid
