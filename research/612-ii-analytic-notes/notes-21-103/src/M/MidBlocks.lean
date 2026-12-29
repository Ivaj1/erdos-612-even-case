import MidRun
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

variable {c : Int}

theorem link1 (h : zone r k c) :
    run r 1 14 13 1 (3306*k+c) (131600*k-5+12*c) (6800*k-3+c) (91928*k-5) (3494*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link2 (h : zone r k c) :
    run r 1 11 15 1 (237*k) (91928*k-5) (3494*k-3) (88610*k-5) (4442*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link3 (h : zone r k c) :
    run r 1 14 13 1 (384*k) (88610*k-5) (4442*k-3) (84002*k-5) (4058*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link4 (h : zone r k c) :
    run r 1 12 14 1 (682*k) (84002*k-5) (4058*k-3) (75136*k-5) (5422*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link5 (h : zone r k c) :
    run r 1 14 13 1 (384*k) (75136*k-5) (5422*k-3) (70528*k-5) (5038*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link6 (h : zone r k c) :
    run r 1 12 14 1 (384*k) (70528*k-5) (5038*k-3) (65536*k-5) (5806*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link7 (h : zone r k c) :
    run r 1 11 15 1 (203*k) (65536*k-5) (5806*k-3) (62694*k-5) (6618*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link8 (h : zone r k c) :
    run r 1 10 15 2 (64*k) (62694*k-5) (6618*k-3) (61862*k-5) (6938*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link9 (h : zone r k c) :
    run r 2 11 14 2 (398*k) (61862*k-5) (6938*k-3) (57086*k-5) (8132*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link10 (h : zone r k c) :
    run r 2 9 15 2 (658*k) (57086*k-5) (8132*k-3) (48532*k-5) (12080*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link11 (h : zone r k c) :
    run r 2 8 16 2 (16*k) (48532*k-5) (12080*k-3) (48308*k-5) (12208*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem link12 (h : zone r k c) :
    run r 2 7 16 2 (166*k) (48308*k-5) (12208*k-3) (45984*k-5) (13702*k-3) := by
  unfold zone at h
  refine ⟨by omega,by decide,by omega,by omega,?_⟩
  intro i hi hi'
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try unfold full
  all_goals omega

theorem access {P : Price} {K : Int} (t : zone r k c) (s : small r K P) :
    skew P (45984*k-5) (13702*k-3)-skew P (131600*k-5+12*c) (6800*k-3+c)≤2*K*(3068*k+c) := by
  have h1 := series s (link1 t)
  have h2 := series s (link2 t)
  have h3 := series s (link3 t)
  have h4 := series s (link4 t)
  have h5 := series s (link5 t)
  have h6 := series s (link6 t)
  have h7 := series s (link7 t)
  have h8 := series s (link8 t)
  have h9 := series s (link9 t)
  have h10 := series s (link10 t)
  have h11 := series s (link11 t)
  have h12 := series s (link12 t)
  grind

end E612.Mid
