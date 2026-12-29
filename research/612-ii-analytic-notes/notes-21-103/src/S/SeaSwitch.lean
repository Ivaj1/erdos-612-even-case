import SeaRoute
namespace E612.Sea
open Hill Bank Bridge Lake
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ : Rat}


def ticket (r A B b : Int) :=
  fence r A B ∧ ceiling r≤5*(A+4*B)+40*b ∧
  (2*(A-B)≤19*b ∨ (6*r-12<A ∧ 2≤b ∧ 2*(A-B)≤19*b+6))

theorem stay (s : Stage r A B C D p q w k N) (t : ticket r A B b)
    (u : k=0 ∨ 19*(27-p-q-w)≤2*q-p-w) : ticket r C D (b-2*k) := by
  obtain ⟨j,h,l⟩:=t
  have g:=(propagate s j.1).2 j
  have d:=Lake.order s
  refine ⟨g,?_,Or.inl ?_⟩
  · by_cases i : 0<k
    · have :=drift s i j (by omega);omega
    have :=(limit4 s j.1.1 j.1.2.1).1;have :=s.debit;omega
  by_cases i : 0<k
  · have a:=travel s i (d:=19) (by omega)
    rcases l with l|⟨f,_,e⟩
    · omega
    obtain ⟨y,z,R,u0,_⟩:=s.step
    have :=Lake.first s
    have :=travel s i (quick u0.toStep (by omega) j f (by omega));omega
  have :=s.debit;omega

theorem landing (s : Step r L x y z R p q w) (i : L≤x) (j : R≤z)
    (t : ticket r x L b) : bill (x-L) (z-R) (p+q+w-27)≤(b:Rat) := by
  obtain ⟨g,h,l⟩:=t
  have b0 : 0≤b := by omega
  by_cases f : 19*(27-p-q-w)≤2*q-p-w
  · rcases l with l|⟨m,n,e⟩
    · exact finishBill (d:=19) s i j b0 (fun _ => ⟨l,f⟩) (by decide)
    exact finishBill (d:=22) s i j b0 (fun a => ⟨by omega,quick s a g m f⟩) (by decide)
  by_cases v : p+q+w≤26
  · have :=fast s v i g.1 (by omega)
    exact finishBill (d:=10) s i j b0 (fun _ => ⟨by omega,ten s v i g.1⟩) (by decide)
  exact finishBill (d:=1) s i j b0 (fun _ => by omega) (by decide)

theorem switchPay (t : ticket r A B b) : funded r A B b := by
  intro C D k N o y z R p q w s u i
  induction s generalizing b with
  | stop v =>
    rw [Int.mul_zero,Int.sub_zero]
    exact landing u.toStep v i t
  | @move A B X Y C D p' q' w' k N I J o s a ih =>
    by_cases v : k=0 ∨ 19*(27-p'-q'-w')≤2*q'-p'-w'
    · rw [show b-2*(k+I)=b-2*k-2*I by omega]
      exact ih (stay s t v) u
    obtain ⟨y0,z0,R0,u0,_⟩:=s.step
    have :=Lake.first s
    have :=fast u0.toStep (by omega) s.start t.1.1 (by omega)
    have :=t.2.1
    exact basic t.1.1 (by omega : 2*(A-B)≤10*b) _ _ _ _ _ _ _ _ _ _ _ (.move s a) u i

theorem clears30 : funded 30 180 35 (2*11-Reef.tag 30 374 27) := by
  rw [tag30]
  apply switchPay
  unfold ticket fence wall ceiling
  decide +kernel
end E612.Sea
