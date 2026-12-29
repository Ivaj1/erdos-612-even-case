import SweepDoor
namespace E612.Corridor
open Contacts
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
variable {r t p q w L x y z R P W i j k n C d a b u v A B : Int}

structure Tile where
  p : Int
  q : Int
  w : Int
  deriving DecidableEq, Repr
def Tile.dx (u : Tile) := u.q-u.w
def Tile.dz (u : Tile) := u.q-u.p
def Tile.fee (u : Tile) (t : Int) := u.p+u.q+u.w-3*t
def Tile.mon (u : Tile) := 0≤u.dx ∧ 0≤u.dz
def Tile.start (u : Tile) (r t A B : Int) := Door u.q u.p (offset r t u.q) A B
def Tile.stop (u : Tile) (r t A B : Int) := Door u.q u.w (offset r t u.q) B A

def dx (l : List Tile) := (l.map Tile.dx).sum
def dz (l : List Tile) := (l.map Tile.dz).sum
def fee (t : Int) (l : List Tile) := (l.map (fun T => T.fee t)).sum

def Walk (r t : Int) : Int → Int → List Tile → Prop
  | _,_,[] => True
  | x,L,h::s => h.mon ∧ h.start r t x L ∧ h.stop r t (x-h.dx) (L+h.dz) ∧
      Walk r t (x-h.dx) (L+h.dz) s

def Box (r t x L R z : Int) (u : Tile) :=
  u.mon ∧ u.start r t x L ∧ u.stop r t R z

variable {l m s : List Tile} {h g : Tile}

theorem subsub (A B C : Int) : A-(B+C)=A-B-C := by omega
theorem total {l m : List Int} (e : l.Perm m) : l.sum=m.sum := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp only [List.sum_cons];omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem splitX (l m : List Tile) : dx (l++m)=dx l+dx m := by simp [dx]
theorem splitZ (l m : List Tile) : dz (l++m)=dz l+dz m := by simp [dz]
theorem splitFee (t : Int) (l m : List Tile) : fee t (l++m)=fee t l+fee t m := by simp [fee]

theorem nonneg (m : ∀ h ∈ l, Tile.mon h) : 0≤dx l ∧ 0≤dz l := by
  induction l with
  | nil => simp [dx,dz]
  | cons h s ih =>
    have a := m h (by simp)
    have b := ih (fun g y => m g (by simp [y]))
    unfold Tile.mon at a
    simp only [dx,dz,List.map_cons,List.sum_cons] at *
    omega

theorem rectangle (b : ∀ h ∈ l, Box r t x L (x-dx l) (L+dz l) h) :
    Walk r t x L l := by
  induction l generalizing x L with
  | nil => trivial
  | cons h s ih =>
    have hh := b h (by simp)
    have tail : ∀ g ∈ s, Box r t x L (x-h.dx-dx s) (L+h.dz+dz s) g := by
      intro g e;have j := b g (by simp [e])
      simp only [dx,dz,List.map_cons,List.sum_cons,subsub,←Int.add_assoc] at j ⊢
      exact j
    obtain ⟨u,v⟩ := nonneg (l:=s) (fun g e => (tail g e).1)
    have w := hh.1
    refine ⟨w,hh.2.1,?_,ih ?_⟩
    · have a := hh.2.2
      have j : dz (h::s)=h.dz+dz s := by simp [dz]
      have k : dx (h::s)=h.dx+dx s := by simp [dx]
      exact move a (by omega) (by omega)
    intro g e
    have a := tail g e
    unfold Tile.mon at w
    exact ⟨a.1,move a.2.1 (by omega) (by omega),a.2.2⟩

theorem permutation (p : l.Perm m) (b : ∀ h ∈ l, Box r t x L (x-dx l) (L+dz l) h) :
    Walk r t x L m ∧ dx l=dx m ∧ dz l=dz m ∧ fee t l=fee t m := by
  have u : dx l=dx m := total (p.map Tile.dx)
  have v : dz l=dz m := total (p.map Tile.dz)
  refine ⟨rectangle ?_,u,v,total (p.map (fun h => h.fee t))⟩
  rw [←u,←v]
  exact fun h j => b h (p.mem_iff.mpr j)

theorem fuse (b : Walk r t x L l) (c : Walk r t (x-dx l) (L+dz l) m) :
    Walk r t x L (l++m) := by
  induction l generalizing x L with
  | nil => simpa [dx,dz] using c
  | cons h s ih =>
    refine ⟨b.1,b.2.1,b.2.2.1,ih b.2.2.2 ?_⟩
    simp only [dx,dz,List.map_cons,List.sum_cons,subsub,←Int.add_assoc] at c ⊢
    exact c

theorem exposed (d : Walk r t x L (l++h::m)) :
    h.mon ∧ h.start r t (x-dx l) (L+dz l) ∧
    h.stop r t (x-dx l-h.dx) (L+dz l+h.dz) := by
  induction l generalizing x L with
  | nil =>
    change Walk r t x L (h::m) at d
    simpa [dx,dz] using And.intro d.1 (And.intro d.2.1 d.2.2.1)
  | cons g l ih =>
    have e := ih (x:=x-g.dx) (L:=L+g.dz) d.2.2.2
    simp only [dx,dz,List.map_cons,List.sum_cons,subsub,←Int.add_assoc] at e ⊢
    exact e

end E612.Corridor
