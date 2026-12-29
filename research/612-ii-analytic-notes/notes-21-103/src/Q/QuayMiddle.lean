import QuaySwitch
namespace E612.Quay
open Sea Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def middle (r x L b : Int) := 80≤r ∧ Cove.door r x L ∧ 40*(x-L)+9*r≤230*b ∧
  703*r-1900≤50*(x+4*L)+275*b

theorem point (s : Step r L x y z R p q w) (a : L≤x) (i : middle r x L b)
    (g : p+q+w≤26)
    (f : 2*(2*q-p-w)<23*(27-p-q-w) ∨ 4*(q-p)-(q-w)<11*(27-p-q-w)) :
    Cove.ten r x L b := by
  obtain ⟨hr,j,c,v⟩:=i
  have d : 2*q-p-w<19*(27-p-q-w) := by
    by_cases h : 19*(27-p-q-w)≤2*q-p-w
    · have :=Cove.fast s g a j h;omega
    omega
  obtain ⟨h,hw,hx⟩:=Cove.slow s g a j d
  obtain ⟨_,_,u0,u1,u⟩:=upperClip s g
  have t:=s.left;have hp:=s.hp;have hL:=h.1
  have e:=(lowTotal s (by omega)).1
  have m:=j.2.2
  refine ⟨j,?_,by omega⟩
  by_cases k : 2*(x-L)≤10*b
  · exact k
  have lk : 3*r<2*(x-L) := by omega
  rcases (show q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ 19≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|h19
  · by_cases d0 : 10≤p
    · have :=u 1 4 18 2 (by decide) (by decide) (by omega) (by omega);omega
    by_cases d1 : p+w≤11
    · by_cases d2 : p≤5
      · have :=u 1 0 5 3 (by decide) (by decide) (by omega) (by omega);omega
      have :=u 1 4 26 3 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 21 29 276 2 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d1 : p≤6
    · have :=Cove.widen s g hL d1 (by decide);omega
    by_cases d0 : 8≤p
    · have :=u 1 4 16 5 (by decide) (by decide) (by omega) (by omega);omega
    have :=u 21 29 234 5 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d1 : p≤5
    · have :=Cove.widen s g hL d1 (by decide);omega
    have b0 : p+w≤8 := by by_cases k0 : w=2 <;> omega
    have :=u 1 4 14 8 (by decide) (by decide) (by omega) (by omega);omega
  · by_cases d1 : p≤4
    · have :=Cove.widen s g hL d1 (by decide);omega
    have :=u 1 4 13 10 (by decide) (by decide) (by omega) (by omega);omega
  · have :=Cove.widen s g hL (by omega : p≤4) (by decide);omega
  have :=(capR s g).2
  have :=Int.mul_le_mul_of_nonneg_right (by omega : p≤3) (by omega : 0≤r);omega

theorem middlePay (h : middle r A B b) : funded r A B b := by
  apply relay (P:=middle r) _ _ h
  · intro A B C D p q w k N s b t
    obtain ⟨hr,j,l,e⟩:=t
    have :=Lake.first s
    by_cases v : k=0
    · have :=Lake.order s;have :=Cove.pass s j
      exact Or.inr ⟨hr,this.1,by omega,by omega⟩
    obtain ⟨y,z,R,u,_⟩:=s.step
    by_cases c : 23*(27-p-q-w)≤2*(2*q-p-w) ∧ 11*(27-p-q-w)≤4*(q-p)-(q-w)
    · have :=speed s (by omega) c.1
      have :=Cove.raiseBy s j (by omega) c.2
      exact Or.inr ⟨hr,(Cove.pass s j).1,by omega,by omega⟩
    exact Or.inl (Cove.tenPay (point u.toStep s.start ⟨hr,j,l,e⟩ (by omega) (by omega)))
  intro L x y z R p q w u a i b t
  by_cases v : p+q+w≤26 ∧ 2*(2*q-p-w)<23*(27-p-q-w)
  · have h:=Cove.tenPay (point u.toStep a t v.1 (Or.inl v.2))
    have :=h _ _ _ _ _ _ _ _ _ _ _ (.stop a) u i
    simpa using this
  have l:=t.2.2.1;have :=u.hr
  exact doubleBill (d:=23) u.toStep a i (by omega) (fun d => ⟨by omega,by omega⟩) (by decide)
end E612.Quay
