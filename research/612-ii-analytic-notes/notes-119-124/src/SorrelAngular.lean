import SorrelPrice
namespace E612.Sorrel
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Harbor
open E612.Cycle
open scoped Classical
variable {T r L x y z R p q w A B m D C : Int} {a u : Harbor.Seq} {n : Nat}

def exceptional (p q w : Int) :=
  (p=19 ∧ q=10 ∧ w=1) ∨ (p=16 ∧ q=11 ∧ w=2) ∨ (p=17 ∧ q=11 ∧ w=1) ∨
  (p=13 ∧ q=12 ∧ w=3) ∨ (p=14 ∧ q=12 ∧ w=2) ∨ (p=15 ∧ q=12 ∧ w=1) ∨
  (p=14 ∧ q=13 ∧ w=1)

theorem away (s : Gate 9 r L x y z R p q w) (g : exceptional p q w) :
    depth 9 r R z≤26*z := by
  have b:=s.e;have t:=s.t;have k:=s.hi;have a:=s.hz;have u:=s.hr
  unfold depth
  rcases g with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem exceptionalEnd (s : Gate 9 r L x y z R p q w) (a : p=15) (b : q=12) (f : w=1) :
    (r-4)*delta r R z/260≤flat 9 r R z := by
  have n:=away s (by unfold exceptional;omega)
  have k:=s.e;have m:=s.f;have u:=s.t;have v:=s.hi;have t:=s.hr
  have g : depth 9 r R z≤3*r := by subst p;subst q;subst w;unfold depth;omega
  have lo : delta r R z≤1560*max 0 (depth 9 r R z) := by unfold delta;omega
  have j:=Int.mul_le_mul_of_nonneg_left lo (show 0≤r-4 by omega)
  have q1 : 6*(r-4)≤slope 9 r := by unfold slope;split <;>first | omega | split <;>omega
  have :=Int.mul_le_mul_of_nonneg_right q1 (show 0≤max 0 (depth 9 r R z) by omega)
  unfold flat
  have e : (r-4)*delta r R z≤260*(slope 9 r*max 0 (depth 9 r R z)) := by grind
  omega

def change (p q w : Int) :=
  3360*(p-w)+546*max 0 (q-w+14*(p-q))

theorem scalar (t : rank9 q (p+q+w-27)) (a : 1≤p) (e : 1≤w)
    (pos : 1≤p+q+w-27) (v : ¬(p=15 ∧ q=12 ∧ w=1))
    (g : D≤change p q w) (g1 : exceptional p q w → D≤3360*(p-w)) :
    D≤43680*(p+q+w-27) ∧ 13*D≤43680*(17*(p+q+w-27)+9-q) := by
  unfold rank9 at t
  unfold change at g
  by_cases k : 4≤p+q+w-27
  · omega
  by_cases y : p+q+w=30
  · by_cases j : q=10 ∧ w=1
    · have :=g1 (by unfold exceptional;left;omega);omega
    omega
  by_cases u : p+q+w=29
  · by_cases j : q=11 ∧ w≤2
    · have :=g1 (by unfold exceptional;right;omega);omega
    omega
  by_cases j : q=12 ∧ w≤3
  · have :=g1 (by unfold exceptional;right;right;right;omega);omega
  by_cases z : q=13 ∧ w=1
  · have :=g1 (by unfold exceptional;right;right;right;right;right;right;omega);omega
  omega

theorem speed (s : Gate 9 r L x y z R p q w) (k : threshold r<excess 9 p q w)
    (v : ¬(p=15 ∧ q=12 ∧ w=1)) :
    (r-4)*(delta r R z-delta r x L)≤43680*cost 9 r p q w := by
  have t:=nine s;unfold rank9 at t
  have h:=s.hi;have b:=s.lo;have hr:=s.hr;have j:=s.hz;have l:=s.hl
  have a:=s.hp;have e:=s.hw
  have g : delta r R z-delta r x L≤change p q w := by unfold change delta depth;omega
  have g1 : exceptional p q w → delta r R z-delta r x L≤3360*(p-w) := by
    intro f;have :=away s f;unfold delta depth at *;omega
  have pos : 1≤p+q+w-27 := by unfold threshold excess at k;split at k <;>omega
  have z0:=scalar t a e pos v g g1
  unfold cost
  by_cases x0 : r=16
  · unfold threshold excess at k;rw [ite_eq_left x0] at k
    subst r
    unfold change at g;omega
  have :=Int.mul_le_mul_of_nonneg_left z0.1 (show 0≤r-17 by omega)
  grind

theorem shield (s : Gate T r L x y z R p q w) (k : threshold r<excess T p q w) :
    W T r R z-W T r x L≤168*cost T r p q w := by
  have d:=flatStep s k
  unfold W
  by_cases e : T=9
  · subst T;simp only [↓reduceIte]
    by_cases v : p=15 ∧ q=12 ∧ w=1
    · have :=exceptionalEnd s v.1 v.2.1 v.2.2;omega
    have u:=speed s k v
    rw [Int.mul_sub] at u;omega
  rw [ite_eq_right e,ite_eq_right e];exact d
end E612.Sorrel
