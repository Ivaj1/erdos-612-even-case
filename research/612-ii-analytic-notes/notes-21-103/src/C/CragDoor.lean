import CragInitial
namespace E612.Crag
open Hill Bank Bridge Lake Port Reef Spire Sea
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}

def rich (r x L b : Int) :=
  4*r≤37*b ∧
  2*20615*(35659*r-281000)≤1000*(2*pr r x L 12+37*20615*b) ∧
  2*20615*(1007*r-25*387)≤25*(2*pr r x L 5+51*20615*b)
def band (r x L : Int) := L≤x ∧ 2*(x-L)≤17*r
def firstKey (r x L b : Int) :=
  2945*(3981*r-216*(x-L))≤40*phi r x L+2945*1850*b
def lastKey (r x L b : Int) :=
  2945*(4004*r+4*(850*r-100*(x-L))) ≤ 100*phi r x L+2945*2550*b ∧
  2945*(3548*r+3*(850*r-100*(x-L))) ≤ 100*phi r x L+2945*1850*b
def openKey (r x L b : Int) := band r x L ∧ 4*r≤37*b ∧
  2*2945*3551*r≤100*(2*phi r x L+2945*37*b) ∧ (firstKey r x L b ∨ lastKey r x L b)

theorem endCredit (hr : 2000≤r) (g : 1≤B) (a : sector r A B) (e : B≤A) :
    1809*r-6834-182*(7-tag r A B) ≤ Spire.core r A B := by
  have v:=tagBound (by omega) a
  have t:=Port.distance (by omega : 16≤r) e g (Int.le_refl (tag r A B))
  unfold sector at a
  unfold Spire.core high ht
  rcases t with t|t|t <;>omega

theorem initial (hr : 2000≤r) (g : 1≤B) (a : sector r A B) (e : B≤A)
    (s : Gains r A B x L I) (w0 : Window r L x y z R p q w) (i : p+q+w≤27) :
    rich r x L (2*I-tag r A B) ∧ firstKey r x L (2*I-tag r A B) := by
  have t:=endCredit (by omega) g a e
  have u:=gain s
  have j:=tagBound (by omega) a
  have c:=low37 w0 hr i
  have k:=low51 w0 hr i
  have z0 : 67*(27*r)-6834-182*(7-tag r A B)≤Spire.core r x L+1675*I := by omega
  have l : Spire.core r x L≤67*(2*x+L+high r L) := by
    have :=show ht r x L≤14*r by unfold ht;omega
    unfold Spire.core;omega
  obtain ⟨l1,l2⟩:=Spire.scale w0 i
  have b1:=w0.hL
  have z1 : 2*x+L+high r L≤25*r := by unfold high;omega
  have po : 0≤adjust r x L := by unfold adjust;omega
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  unfold firstKey phi
  unfold high at l
  omega

theorem inward (t : rich r x L b) (g : band r x L) (i : firstKey r x L b) (hr : 2000≤r) :
    openKey r x L b := by
  have v : 0≤Basin.paid r x L := by unfold Basin.paid;omega
  unfold rich pr at t;exact ⟨g,t.1,by omega,Or.inl i⟩

theorem keep (t : rich r x L b) (a : L≤x) (s : Window r L x y z R p q w)
    (g : 27≤p+q+w) (hr : 2000≤r) : rich r R z (b+2*(p+q+w-27)) := by
  have :=g37 s a g hr;have :=g51 s a g hr
  unfold rich at *;omega

theorem deliver (t : rich r x L b) (a : 17*r<2*(x-L)) (s : Window r L x y z R p q w)
    (g : 27≤p+q+w) (hr : 2000≤r) (u : band r R z) :
    openKey r R z (b+2*(p+q+w-27)) := by
  have i:=keep t (by omega) s g hr
  have j:=extra s (by omega) g hr
  have :=s.left;have :=s.right
  have v : 0≤Basin.paid r R z := by unfold Basin.paid;omega
  unfold rich pr at t i
  unfold pr at j
  exact ⟨u,i.1,by omega,Or.inr (by unfold lastKey;omega)⟩
end E612.Crag
