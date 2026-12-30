import SpruceGain
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

def line (c k b r : Rat) : Rates := fun i=>1000000*(c*r-b)-k*i
def crest (b r : Rat) : Rates :=
  fun i=>max (max (line 49 5000 b r i) (line 43 2800 b r i)) (line 25 0 b r i)

def Panel (M F : Rates) (n : Nat) (c k b r budget : Rat) :=
  ∃ W : Rates,
    (∀j,j<n → F j-F (j+1)≤W (j+1)-W j) ∧
    (∀j,j<n → M (j+1)-M j-k≤W (j+1)-W j) ∧
    1000000*(c*r-b)+W n-W 0≤budget

theorem panel (v : Panel M F n e f g l z) :
    offset M F (line e f g l) n≤M 0+F n+z := by
  obtain ⟨W,h,u,c⟩:=v
  have t:=dominates (K:=line e f g l) (M:=M)
    (by intro j d;have :=u j d;unfold line;grind) h
  unfold line at *;grind

theorem panels (a : Panel M F n 49 5000 g l z)
    (b : Panel M F n 43 2800 g l z) (c : Panel M F n 25 0 g l z) :
    offset M F (crest g l) n≤M 0+F n+z := by
  have P:=minimal.mp (panel a)
  have Q:=minimal.mp (panel b)
  have R:=minimal.mp (panel c)
  apply minimal.mpr
  intro i d;have :=P i d;have :=Q i d;have :=R i d
  unfold crest;grind

theorem exactCap (a : Panel M F n 49 5000 g l z)
    (b : Panel M F n 43 2800 g l z) (c : Panel M F n 25 0 g l z)
    (v : F n+z≤F x+w+t*m) :
    offset (fun i=>M i-M 0) F (crest g l) n≤F x+w+t*m := by
  have e:=minimal.mp (panels a b c)
  apply minimal.mpr
  intro j d;have :=e j d;grind

theorem convert (v : M x-M y≥ -t*m) (u : -t*m+z-w≤F y-F x) :
    (M y-M 0)-(M x-M 0)≤t*m ∧ F x-F y+z-w≤t*m := by grind

theorem grid {ρ b X H : Int} (e : 0≤ρ) :
    (49000*ρ-5*X≤H+1000*b ∧ 215000*ρ-14*X≤5*(H+1000*b) ∧
     25000*ρ≤H+1000*b) ↔
    0≤1000000*b-
      max (max (49000000*ρ-5000*X-1000*H) (43000000*ρ-2800*X-1000*H))
        (25000000*ρ-1000*H) := by omega

end E612.Spruce
