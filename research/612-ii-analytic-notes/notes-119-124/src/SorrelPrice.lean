import SorrelPast
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def excess (T p q w : Int) := p+q+w-3*T
def depth (T r A B : Int) := 3*T*r- (4*T-4) -2*(A+B)
def slope (T r : Int) := if T=8 then 7*(r-3) else if r=16 then 6*(r-4) else 6*(r-3)
def flat (T r A B : Int) := slope T r * max 0 (depth T r A B)
def delta (r A B : Int) :=
  120*(14*depth 9 r A B-3*r)+273*max 0 (depth 9 r A B-26*max 0 B)
def W (T r A B : Int) :=
  if T=9 then max (flat T r A B) ((r-4)*delta r A B/260) else flat T r A B
def base (A B : Int) := 56*(A-B)
def margin0 (T r A B : Int) := W T r A B-base A B
def fixed (r A B : Int) := 8*(9*r+4)*(A-B)
-- The common price unit is 1/168. For closed orbits use slope 3/7 after D/3.
theorem zero (s : Gate T r L x y z R p q w) :
    168*cost T r p q w+base x L-base R z=56*(3*r-1)*excess T p q w := by
  have :=s.hi;have :=s.lo
  unfold base cost excess;grind

theorem full (s : Gate T r L x y z R p q w) :
    fixed r R z-fixed r x L≤168*cost T r p q w := by
  have a:=s.hi;have b:=s.lo;have c:=s.hp;have d:=s.hw
  have v : 3*(R-z-(x-L))≤7*(p+q+w-3*T) := by
    rcases s.ht with g|g
    · subst T;have :=eight s;unfold rank8 at *;omega
    subst T;have :=nine s;unfold rank9 at *;omega
  have :=Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by have :=s.hr;omega)
  unfold fixed cost;grind

theorem ratio (s : Gate T r L x y z R p q w) (k : threshold r<excess T p q w) :
    slope T r*(2*(p-w))≤168*cost T r p q w ∧ 0≤168*cost T r p q w := by
  have : 1≤excess T p q w := by unfold threshold at k;split at k <;>omega
  have a:=s.hp;have b:=s.hw;have c:=s.hr
  have v:=Int.mul_le_mul_of_nonneg_right (show 16≤r from c) (show 0≤excess T p q w by omega)
  unfold excess at *;unfold cost slope
  rcases s.ht with g|g
  · subst T
    have t:=eight s;unfold rank8 at t
    have j : p-w≤12*(p+q+w-24) ∧ 13*(p-w)≤12*(16*(p+q+w-24)+8-q) := by omega
    have :=Int.mul_le_mul_of_nonneg_left j.1 (show 0≤r-16 by omega)
    simp only [↓reduceIte];grind
  subst T
  have t:=nine s;unfold rank9 at t
  simp only [show (9:Int)≠8 by decide,↓reduceIte]
  by_cases j : r=16
  · unfold threshold at k;rw [ite_eq_left j] at k
    rw [ite_eq_left j,j];omega
  rw [ite_eq_right j]
  have f : p-w≤14*(p+q+w-27) ∧ 14*(p-w)≤14*(17*(p+q+w-27)+9-q) := by omega
  have :=Int.mul_le_mul_of_nonneg_left f.1 (show 0≤r-17 by omega)
  grind

theorem flatStep (s : Gate T r L x y z R p q w) (k : threshold r<excess T p q w) :
    flat T r R z-flat T r x L≤168*cost T r p q w := by
  have g:=ratio s k
  have j : max 0 (depth T r R z)-max 0 (depth T r x L)≤max 0 (2*(p-w)) := by
    have :=s.lo;have :=s.hi;unfold depth;omega
  have l : 0≤slope T r := by have :=s.hr;unfold slope;split <;> first | omega | split <;>omega
  have :=Int.mul_le_mul_of_nonneg_left j l
  unfold flat
  by_cases d : 0≤2*(p-w)
  · rw [show max 0 (2*(p-w))=2*(p-w) by omega] at *
    grind
  rw [show max 0 (2*(p-w))=0 by omega] at *
  grind
end E612.Sorrel
