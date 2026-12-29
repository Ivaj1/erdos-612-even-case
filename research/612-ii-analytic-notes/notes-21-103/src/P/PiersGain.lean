import PiersCut
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem credit3 (s : Step 3 L x y z R p q w) (d : 0≤cost 3 p q w) (o : w≤p)
    (x0 : fits 3 x y p q) :
    tent 3 R z-tent 3 x L≤264*cost 3 p q w := by
  have hp := s.hp;have hw:=s.hw;have u:=low s
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have :=s.triple
  have st:=s.start;have ft:=s.finish
  unfold lit at st ft
  unfold cost at d ⊢
  by_cases e : p=10 ∧ q=8 ∧ w=1 ∨
      p=9 ∧ q=8 ∧ w=2 ∨
      p=8 ∧ q=8 ∧ w=3 ∨
      p=9 ∧ q=9 ∧ w=1 ∨
      p=8 ∧ q=9 ∧ w=2 ∨
      p=12 ∧ q=7 ∧ w=1 ∨
      p=11 ∧ q=7 ∧ w=2 ∨
      p=11 ∧ q=8 ∧ w=1 ∨
      p=10 ∧ q=9 ∧ w=1
  · have :=s.first;have :=s.last
    rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals simp [tent,wedge,face,reserve,edgeLine]
    all_goals split <;> split <;> omega
  have l : (q-w)-3*(q-p)≤3*(3*(p+q+w-18)+6-q) := by grind (branches := 3500)
  clear e
  have b : 1*(p+w-2*q)≤6*(3*(p+q+w-18)+6-q) := by omega
  clear u
  simp [tent,wedge,face,reserve,edgeLine]
  split <;> split <;> omega

theorem credit4 (s : Step 4 L x y z R p q w) (d : 0≤cost 4 p q w) (o : w≤p)
    (x0 : fits 4 x y p q) :
    tent 4 R z-tent 4 x L≤264*cost 4 p q w := by
  have hp := s.hp;have hw:=s.hw;have u:=low s
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have :=s.triple
  have st:=s.start;have ft:=s.finish
  unfold lit at st ft
  unfold cost at d ⊢
  by_cases e : p=10 ∧ q=8 ∧ w=1 ∨
      p=9 ∧ q=8 ∧ w=2 ∨
      p=9 ∧ q=9 ∧ w=1 ∨
      p=8 ∧ q=10 ∧ w=1 ∨
      p=12 ∧ q=7 ∧ w=1 ∨
      p=11 ∧ q=8 ∧ w=1
  · have :=s.first;have :=s.last
    obtain ⟨a,xa,ya⟩ := x0 rfl
    have aa : a≤3 ∨ 4≤a := by omega
    rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals simp [tent,wedge,face,reserve,edgeLine]
    all_goals split <;> split <;> first | omega | (rcases aa with ha|ha <;> omega)
  have l : (q-w)-4*(q-p)≤3*(4*(p+q+w-18)+6-q) := by grind (branches := 3500)
  clear e
  have b : 4*(p+w-2*q)≤6*(4*(p+q+w-18)+6-q) := by omega
  clear u
  simp [tent,wedge,face,reserve,edgeLine]
  split <;> split <;> omega

theorem credit5 (s : Step 5 L x y z R p q w) (d : 0≤cost 5 p q w) (o : w≤p)
    (x0 : fits 5 x y p q) :
    tent 5 R z-tent 5 x L≤264*cost 5 p q w := by
  have hp := s.hp;have hw:=s.hw;have u:=low s
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have :=s.triple
  have st:=s.start;have ft:=s.finish
  unfold lit at st ft
  unfold cost at d ⊢
  by_cases e : p=10 ∧ q=8 ∧ w=1
  · have :=s.first;have :=s.last
    rcases e with ⟨rfl,rfl,rfl⟩
    all_goals simp [tent,wedge,face,reserve,edgeLine]
    all_goals split <;> split <;> omega
  have l : (q-w)-4*(q-p)≤4*(5*(p+q+w-18)+6-q) := by grind (branches := 3500)
  clear e
  have b : 5*(p+w-2*q)≤8*(5*(p+q+w-18)+6-q) := by omega
  have a : 11*(p+w-2*q)+14*(q-w-3*(q-p))≤33*(5*(p+q+w-18)+6-q) := by omega
  clear u
  simp [tent,wedge,face,reserve,edgeLine]
  split <;> split <;> omega

end E612.Piers
