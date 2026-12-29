import SweepBody
namespace E612.Sweep
open Seams Spine Ledger Spacing Loop
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
variable {r v w b t l : Int} {i j k n : Nat} {a u : Ledger.Seq} {ws : List Int}

variable {p q w L x y z R : Int}

def miss (r x L R z p q w : Int) : Prop :=
  120*(p+q+w-27)+price r x L-price r R z<0

def inside (r x z p q w : Int) : Prop :=
  p+q+w<27 ∧ (66≤r →
    x<threshold (r-1) ∧ z<threshold (r-1) ∧
    (4*x≤7*(r-1) → (q-w)<6*(27-p-q-w)) ∧
    (4*z≤7*(r-1) → (q-p)<6*(27-p-q-w)) ∧
    (4*x≤7*(r-1) → 4*z≤7*(r-1) → 3*(q-9)<5*(27-p-q-w)))

theorem sidePay (c : Step r L x y z R p q w) (d : p+q+w<27) (h : 66≤r) (e : 4*z≤7*(r-1)) :
    20*(q-p) ≤ toll (r-1) z-toll (r-1) L := by
  have := (decline c d).2.1; have := c.left
  have l : 20*(q-p) ≤ low (r-1) z-low (r-1) L := by unfold low roof;omega
  have f : high (r-1) L≤high (r-1) z := by unfold high;omega
  unfold toll;omega

theorem screen (c : Step r L x y z R p q w) (e : miss r x L R z p q w) :
    inside r x z p q w := by
  unfold miss at e
  have d : p+q+w<27 := by
    by_cases t : 27≤p+q+w
    · have := nonred c t;omega
    omega
  refine ⟨d,fun h => ?_⟩
  have t := flip c
  have l := rim c d h
  have g := rim t (by omega) h
  have f := sidePay c d h
  have v := sidePay t (by omega) h
  have a := firm (N:=r-1) (x:=R) (y:=x)
  have b := firm (N:=r-1) (x:=L) (y:=z)
  have := decline c d
  unfold price at *
  omega

def event (r : Int) (a u : Ledger.Seq) (i : Nat) :=
  miss r (a (i+1)) (a i) (a (i+4)) (a (i+3)) (u (i+1)) (u (i+2)) (u (i+3))

theorem locate (d : Word r a u) (b : chain r a i k) (g : account r a u i k<0) :
    ∃ j, j<k ∧ event r a u (i+3*j) ∧ Red r a u (i+3*j) ∧
      inside r (a (i+3*j+1)) (a (i+3*j+3)) (u (i+3*j+1)) (u (i+3*j+2)) (u (i+3*j+3)) := by
  induction k generalizing i with
  | zero => simp [account,rent,HalfCore.total] at g
  | succ k ih =>
    obtain ⟨x,y,c⟩ := peel b
    by_cases h : event r a u i
    · have f := screen (cut d x y) h
      exact ⟨0,by omega,h,⟨x,y,f.1⟩,f⟩
    have e : account r a u (i+3) k<0 := by
      unfold account at *
      rw [show 3*(k+1)=3+3*k by omega,splice,three,←Nat.add_assoc] at g
      unfold event miss at h
      rw [show i+3+1=i+4 by omega]
      omega
    obtain ⟨j,l,t,a1,f⟩ := ih c e
    refine ⟨j+1,by omega,?_⟩
    rw [show i+3*(j+1)=i+3+3*j by omega]
    exact ⟨t,a1,f⟩

theorem obstruction (hr : 16≤r) (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : HalfCore.Checks r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (bad : HalfCore.total a 0 n<9*r*n) :
    ∃ (s : Scale r), ∃ i f m g j, Fault s a u n i f m g ∧
     paid r a u (i+3) (f+m+g)<0 ∧
     score r a u (i+3+3*f) m<0 ∧ account r a u (i+3+3*f) m<0 ∧ j<m ∧
     (let l := i+3+3*f+3*j
      event r a u l ∧ Red r a u l ∧
      inside r (a (l+1)) (a (l+3)) (u (l+1)) (u (l+2)) (u (l+3))) := by
  obtain ⟨s⟩ := Spine.scaleExists hr
  obtain ⟨i,f,m,g,h⟩ := Spine.fromChecks s hr ha hu tr cc pa pu bad
  have w := Balance.fromPhysical hr ha hu tr cc
  obtain ⟨c,v,e,t⟩ := negativeBody w h
  have := debt w h.middle.pos v e
  have l : account r a u (i+3+3*f) m<0 := by omega
  obtain ⟨j,d,k⟩ := locate w c l
  exact ⟨s,i,f,m,g,j,h,negative w h,t,l,d,k⟩

end E612.Sweep
