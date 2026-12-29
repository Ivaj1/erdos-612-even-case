import ChannelFork
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

variable {i j0 k n : Nat}
variable (s : Line r n)


def Left (s : Line r n) (l : Nat) := l=0 ∨ ∃ i : Nat, l=i+1 ∧ forward s i
def Right (s : Line r n) (d : Nat) := d=n ∨ reverse s d

theorem lastHot (k : Nat) :
    ∃ i : Nat, i≤k ∧ Left s i ∧ ∀ j, i≤j → j<k → ¬forward s j := by
  induction k with
  | zero => exact ⟨0,by omega,.inl rfl,by intros;omega⟩
  | succ k ih =>
    by_cases t : forward s k
    · exact ⟨k+1,by omega,.inr ⟨k,rfl,t⟩,by intros;omega⟩
    obtain ⟨i,h,l,v⟩ := ih
    refine ⟨i,by omega,l,?_⟩
    intro j a b
    by_cases e : j=k
    · subst j;exact t
    exact v j a (by omega)

theorem firstHot {i : Nat} (lo : i≤n) :
    ∃ k : Nat, i≤k ∧ k≤n ∧ Right s k ∧ ∀ j, i≤j → j<k → ¬reverse s j := by
  by_cases a : Right s i
  · exact ⟨i,by omega,lo,a,by intros;omega⟩
  have less : i<n := by unfold Right at a;omega
  obtain ⟨k,b,g,h,j⟩ := firstHot (i:=i+1) (by omega)
  refine ⟨k,by omega,g,h,?_⟩
  intro l l1 l2
  by_cases e : l=i
  · subst l;exact fun h => a (.inr h)
  exact j _ (by omega) l2
termination_by n-i
decreasing_by omega

def Quiet (s : Line r n) (l d : Nat) : Prop :=
  ∀ j, l≤j → j<d → ¬forward s j ∧ ¬reverse s j

theorem parts (hr : r<1010) :
    ∃ l d : Nat, l≤d ∧ d≤n ∧ Left s l ∧ Right s d ∧
      (∀ j, j≤l → s.T j≤s.T l) ∧ (∀ j, d≤j → j≤n → s.T d≤s.T j) ∧ Quiet s l d := by
  obtain ⟨l,a,b,c⟩ := lastHot s n
  obtain ⟨d,g,h,u,v⟩ := firstHot s a
  refine ⟨l,d,g,h,b,u,?_,?_,?_⟩
  · intro j e
    rcases b with rfl|⟨i,rfl,t⟩
    · have : j=0 := by omega
      subst j;omega
    by_cases en : j=i+1
    · subst j;omega
    exact upTo s hr (by omega) a t
  · intro j e f
    rcases u with rfl|t
    · have : j=d := by omega
      subst j;omega
    by_cases v : j=d
    · subst j;omega
    exact fromHere s hr (by omega) f t
  intro j e f
  exact ⟨c j e (by omega),v j e f⟩

theorem middle {l d : Nat} (v : Quiet s l d) (u : d≤n)
    (lo : l≤i) (hi : i<d) (pos : 1≤s.T (i+1)-s.T i)
    (g : Room 12 c b) :
    ((s.Q i:Rat)-s.W i)*c+((s.P i:Rat)-s.Q i)*b ≤ ((s.T (i+1)-s.T i:Int):Rat) := by
  have h := s.cost i (by omega)
  have k := v i lo hi
  have f := fair (s.step i (by omega)) (by omega) k.1 k.2
  have := pass (by decide : (2:Int)≤12) (by omega : 1≤s.P i+s.Q i+s.W i-27) f g
  rw [h];grind
end E612.Channel
