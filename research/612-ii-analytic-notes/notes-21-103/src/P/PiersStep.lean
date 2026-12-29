import PiersGain
import PiersRed
namespace E612.Piers
open E612.Dock (Step cost lit low flip)
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}

theorem ordered (s : Step r L x y z R p q w) (h : r≤5) (o : w≤p)
    (x0 : fits r x y p q) (z0 : fits r z y w q) :
    tent r R z-tent r x L≤264*cost r p q w := by
  have := s.hr
  rcases (show r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl
  · by_cases d : 0≤cost 3 p q w
    · exact credit3 s d o x0
    exact debit3 s (by omega) o x0 z0
  · by_cases d : 0≤cost 4 p q w
    · exact credit4 s d o x0
    exact debit4 s (by omega) o x0 z0
  · by_cases d : 0≤cost 5 p q w
    · exact credit5 s d o x0
    exact debit5 s (by omega) o x0 z0

theorem mainStep (s : Step r L x y z R p q w) (h : r≤5)
    (x0 : fits r x y p q) (z0 : fits r z y w q) :
    tent r R z-tent r x L≤264*cost r p q w := by
  by_cases o : w≤p
  · exact ordered s h o x0 z0
  have v := ordered (flip s) h (by omega) z0 x0
  rw [symm r L x,symm r z R,show cost r w q p=cost r p q w by unfold cost;grind] at v
  omega
end E612.Piers
