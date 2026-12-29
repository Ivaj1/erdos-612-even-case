import QuayEight
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def hinge (r x L : Int) := 8*coin r x L-3*max 0 (410*r-coin r x L)

theorem advance (s : Stage r A B C D p q w k N) (g : zone r A B) :
    hinge r A B+3608*k≤hinge r C D := by
  have :=Lake.first s
  by_cases d : 0<k
  · have l:=pay s g d
    by_cases h : short p q w
    · obtain ⟨rfl,rfl,rfl⟩:=h
      obtain ⟨y,z,R,u,_⟩:=s.step
      obtain ⟨_,_,a,b,_⟩:=upperClip u.toStep (by omega)
      have :=u.left
      have :=eightGain s g
      have : coin r A B≤410*r-328 := by unfold coin cut;omega
      unfold hinge;omega
    have j : 451≤fare r A p q w := by unfold fare;split <;> first | omega | simp [h]
    have :=Int.mul_le_mul_of_nonneg_right j s.debit
    unfold hinge;omega
  have :=(pass s g).2;unfold hinge;omega

def guard (r x L b : Int) := 80≤r ∧ zone r x L ∧ 41*(53*r-140)≤4*coin r x L+656*b ∧
  328*(72*r-180)≤5*hinge r x L+9020*b

theorem stay (s : Stage r A B C D p q w k N) (g : guard r A B b) : guard r C D (b-2*k) := by
  obtain ⟨hr,i,u,v⟩:=g
  have :=eightGain s i;have :=advance s i
  exact ⟨hr,(pass s i).1,by omega,by omega⟩

def ten (r x L b : Int) := guard r x L b ∧ 20*(x-L)+r≤100*b

theorem turn (s : Step r L x y z R p q w) (a : L≤x) (i : ten r x L b)
    (g : p+q+w≤26) (f : 2*q-p-w<10*(27-p-q-w)) : eight r x L b := by
  obtain ⟨⟨hr,j,c,h⟩,l⟩:=i
  refine ⟨j,?_,c⟩
  by_cases d : r<5*(x-L)
  · have :=sprint s a j g f hr d
    unfold hinge coin cut at h;omega
  omega

theorem tenPay (h : ten r A B b) : funded r A B b := by
  apply relay (P:=ten r) _ _ h
  · intro A B C D p q w k N s b t
    have l:=t.2
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s
      exact Or.inr ⟨stay s t.1,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 10*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      exact Or.inr ⟨stay s t.1,by omega⟩
    exact Or.inl (eightPay (turn u.toStep s.start t (by omega) (by omega)))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<10*(27-p-q-w)
  · have h:=eightPay (turn u.toStep a t v.1 v.2)
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2;have :=u.hr
  exact finishBill (d:=10) u.toStep a i (by omega) (fun d => ⟨by omega,by omega⟩) (by decide)
end E612.Quay
