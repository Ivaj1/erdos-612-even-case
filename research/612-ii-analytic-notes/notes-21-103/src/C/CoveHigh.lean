import CoveLane
namespace E612.Cove
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def high (r x L b : Int) :=
  door r x L ∧ 200*(x-L)+441*r+360≤1900*b ∧ 703*r-1900≤50*(x+4*L)+275*b

theorem shift (s : Step r L x y z R p q w) (g : p+q+w≤26) (i : L≤x)
    (j : high r x L b) (v : 2*q-p-w<19*(27-p-q-w)) :
    ten r x L b ∨ (lane p q w ∧ 49*r+40<20*(x-L)) := by
  obtain ⟨d,f,h⟩:=j
  have :=s.hr;have :=d.2.2
  have u : 175*r-460≤14*(x+4*L)+63*b := by omega
  by_cases a : 20*(x-L)≤49*r+40
  · exact Or.inl ⟨d,by omega,u⟩
  rcases sparse s g i d v (by omega) with z|z
  · exact Or.inl ⟨d,by omega,u⟩
  exact Or.inr ⟨z,by omega⟩

theorem laneBill (s : Step r L x y z R p q w) (h : lane p q w)
    (j : 703*r-1900≤50*(x+4*L)+275*b) :
    200*(x-L+19*(27-p-q-w)-(2*q-p-w))+441*r+360≤1900*b := by
  have k : p+q+w≤26 := by unfold lane at h;omega
  obtain ⟨_,_,a,d,_⟩:=upperClip s k
  have :=s.hr;have :=s.left
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem onward (s : Stage r A B C D p q w k N) (t : 0<k)
    (h : lane p q w) (j : high r A B b) : high r C D (b-2*k) := by
  obtain ⟨y,z,R,u,_⟩:=s.step
  obtain ⟨i,f,d⟩:=j
  have a:=laneBill u.toStep h d
  have :=Lake.first s
  have z0 : 11*(27-p-q-w)≤4*(q-p)-(q-w) := by unfold lane at h;omega
  have :=raiseBy s i t z0
  have :=ratio s
  refine ⟨(pass s i).1,?_,by omega⟩
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem highPay (j : high r A B b) : funded r A B b := by
  apply relay (P:=high r) _ _ j
  · intro A B C D p q w k N s b t
    obtain ⟨g,f,h⟩:=t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s
      have :=(pass s g).2
      exact Or.inr ⟨(pass s g).1,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 19*(27-p-q-w)≤2*q-p-w
    · have :=travel s (by omega) c
      have :=raiseBy s g (by omega) (fast u.toStep (by omega) s.start g c)
      exact Or.inr ⟨(pass s g).1,by omega,by omega⟩
    rcases shift u.toStep (by omega) s.start ⟨g,f,h⟩ (by omega) with y|⟨y,_⟩
    · exact Or.inl (tenPay y)
    exact Or.inr (onward s (by omega) y ⟨g,f,h⟩)
  intro L x y z R p q w u a i b t
  have l:=t.2.1;have :=u.hr
  by_cases v : p+q+w≤26 ∧ 2*q-p-w<19*(27-p-q-w)
  · rcases shift u.toStep v.1 a t v.2 with d|⟨d,f⟩
    · have :=tenPay d _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
      simpa using this
    have :=u.left;have :=u.right;unfold lane at d;omega
  exact finishBill (d:=19) u.toStep a i (by omega) (fun d => ⟨by omega,by omega⟩) (by decide)
end E612.Cove
