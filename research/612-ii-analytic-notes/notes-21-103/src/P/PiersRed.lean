import PiersShrink
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem debit3 (s : Step 3 L x y z R p q w) (d : cost 3 p q w<0) (o : w≤p)
    (x0 : fits 3 x y p q) (z0 : fits 3 z y w q) :
    tent 3 R z-tent 3 x L≤264*cost 3 p q w := by
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have := s.triple
  have :=s.first;have :=s.last
  rcases cases3 s d o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals simp [tent,wedge,face,reserve,edgeLine,cost]
  all_goals split <;> split <;> omega

theorem debit4 (s : Step 4 L x y z R p q w) (d : cost 4 p q w<0) (o : w≤p)
    (x0 : fits 4 x y p q) (z0 : fits 4 z y w q) :
    tent 4 R z-tent 4 x L≤264*cost 4 p q w := by
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have := s.triple
  have :=s.first;have :=s.last
  obtain ⟨a,xa,ya⟩ := x0 rfl
  obtain ⟨b,zb,yb⟩ := z0 rfl
  have bd := (shrink s d (by decide)).2.2.2.2.2
  have aa : a≤3 ∨ 4≤a := by omega
  have bb : b≤3 ∨ 4≤b := by omega
  rcases cases4 s d o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals simp [tent,wedge,face,reserve,edgeLine,cost]
  all_goals split <;> split <;> first | omega | (rcases aa with ha|ha <;> rcases bb with hb|hb <;> omega)

theorem debit5 (s : Step 5 L x y z R p q w) (d : cost 5 p q w<0) (o : w≤p)
    (x0 : fits 5 x y p q) (z0 : fits 5 z y w q) :
    tent 5 R z-tent 5 x L≤264*cost 5 p q w := by
  have :=s.hL;have :=s.hR;have :=s.left;have :=s.right;have := s.triple
  have :=s.first;have :=s.last
  rcases cases5 s d o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals simp [tent,wedge,face,reserve,edgeLine,cost]
  all_goals split <;> split <;> omega

end E612.Piers
