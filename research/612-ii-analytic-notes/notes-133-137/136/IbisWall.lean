import IbisSmall
namespace E612.Ibis
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def slot (r A B : Int) := 12*r-14-A-B
def extra (r A B : Int) :=
  min (39*slot r A B) (36*slot r A B-max 0 (18*B-3*r)+50*max 0 (4-B))
def shell (r A B : Int) :=
  max 0 (max (33*slot r A B) (max (36*slot r A B-8*r) (extra r A B)))
def roof (r A B : Int) := (r-4)*shell r A B

theorem cap (hr : 92≤r) :
    shell r x L≤39*max 0 (slot r x L) ∧ 33*slot r x L≤shell r x L := by
  unfold shell extra;omega

theorem corner (s : Gate r L x y z R p q w)
    (a : (p=13 ∧ q=11 ∧ w=1) ∨ (p=12 ∧ q=11 ∧ w=2)) :
    extra r R z≤33*slot r R z ∧ 36*slot r R z-8*r≤33*slot r R z := by
  have :=s.hr;have :=s.hz;have :=s.t;have :=s.e;have :=s.f;have :=s.hi;have :=s.edge
  unfold extra slot
  rcases a with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

theorem twelve (e : A=B+11) (d : 4≤z) :
    max 0 (min (39*A) (36*A-max 0 (18*z-3*r)+50*max 0 (4-z)))-
      max 0 (min (39*B) (36*B-max 0 (18*z-3*r)+50*max 0 (4-z))) ≤ 396 := by
  by_cases c : A≤0
  · omega
  by_cases k : B≤0 <;> omega

theorem clip (g : 0≤l) (j : 0≤k) (f : 39*(A-B)≤l) (v : 88*39*(A-B)≤k)
    (x : 36*(A-B)-a+b+50*(c-d)≤l) (z0 : 88*(36*(A-B)-a+b+50*(c-d))≤k) :
    max 0 (min (39*A) (36*A-a+50*c))-max 0 (min (39*B) (36*B-b+50*d))≤l ∧
    88*(max 0 (min (39*A) (36*A-a+50*c))-max 0 (min (39*B) (36*B-b+50*d)))≤k := by omega

theorem reach (s : Gate r L x y z R p q w) (t0 : 25≤p+q+w) :
    shell r R z-shell r x L≤396*(p+q+w-24) ∧
    88*(shell r R z-shell r x L)≤396*(92*(p+q+w-24)+8-q) := by
  have h:=rawLevels s;unfold rank at h
  have a:=s.lo;have b:=s.hi;have f:=s.hp;have g:=s.hw;have hr:=s.hr
  have j:=s.hz;have v:=s.hl
  have e : slot r R z=slot r x L+(p-w) := by unfold slot;omega
  have c1 : 33*(p-w)≤396*(p+q+w-24) ∧
    88*33*(p-w)≤396*(92*(p+q+w-24)+8-q) ∧ 0≤92*(p+q+w-24)+8-q := by omega
  by_cases e1 : (p=13 ∧ q=11 ∧ w=1) ∨ (p=12 ∧ q=11 ∧ w=2)
  · have :=corner s e1;unfold shell;omega
  have c2 : 36*(p-w)≤396*(p+q+w-24) ∧
    88*36*(p-w)≤396*(92*(p+q+w-24)+8-q) := by omega
  have c3 : max 0 (extra r R z)-max 0 (extra r x L)≤396*(p+q+w-24) ∧
    88*(max 0 (extra r R z)-max 0 (extra r x L))≤396*(92*(p+q+w-24)+8-q) := by
    by_cases m : p+q+w=25
    · by_cases d : q=12 ∧ w=1
      · have t:=s.t;have k:=s.e
        obtain ⟨rfl,rfl,rfl⟩ : p=12 ∧ q=12 ∧ w=1 := by omega
        have : 4≤z := by omega
        have w0 := twelve (r:=r) e this
        have x0 : L=z := by omega
        rw [x0] at w0 ⊢
        have f0 : max 0 (extra r R z)-max 0 (extra r x z)≤396 := w0
        omega
      have :=s.hp
      have d0 : L≤z ∧ p-w≤10 ∧ 88*39*(p-w)≤396*(92+8-q) := by omega
      have d1 : max 0 (18*L-3*r)≤max 0 (18*z-3*r) ∧ max 0 (4-z)≤max 0 (4-L) := by omega
      clear h e1 d
      unfold extra;apply clip <;> omega
    have t : max 0 (18*L-3*r)-max 0 (18*z-3*r)≤18*max 0 (p-q) ∧ max 0 (4-z)≤3 := by omega
    have d0 : 39*(p-w)≤396*(p+q+w-24) ∧
      88*39*(p-w)≤396*(92*(p+q+w-24)+8-q) ∧
      36*(p-w)+18*max 0 (p-q)+150≤396*(p+q+w-24) ∧
      88*(36*(p-w)+18*max 0 (p-q)+150)≤396*(92*(p+q+w-24)+8-q) := by omega
    clear h e1 c2
    have zz : 0≤max 0 (4-L) := by omega
    unfold extra;apply clip <;> omega
  clear h e1
  unfold shell;omega

theorem slide (s : Gate r L x y z R p q w) (v : 25≤p+q+w) :
    roof r R z-roof r x L≤396*(r*(p+q+w-24)+8-q) := by
  obtain ⟨j,k⟩:=reach s v
  have b:=Int.mul_le_mul_of_nonneg_left j (show 0≤r-92 by have :=s.hr;omega)
  unfold roof;grind

theorem extent (s : Gate r L x y z R p q w) (t0 : p+q+w≤24) :
    x≤10*r ∧ x+L≤11*r ∧ (x≤7*r ∨ 3*x≤20*r+10*L-20 ∨ 5*x≤36*r+9*L-9) := by
  obtain ⟨hq,hw,hp,xx,_,e⟩:=rawSize s t0
  have v:=s.e;have t:=s.t;have a:=s.lo;have h:=s.hr;have l:=s.hl
  have :=Int.mul_le_mul_of_nonneg_right (show p≤10 by omega) (show 0≤r by omega)
  refine ⟨by omega,e,?_⟩
  by_cases k : p≤7
  · have :=Int.mul_le_mul_of_nonneg_right k (show 0≤r by omega)
    omega
  have j : q=13 ∨ q=14 ∨ q=15 := by omega
  have g : p=8 ∨ p=9 ∨ p=10 := by omega
  rcases j with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> omega

def axis (r A B : Int) := 10000*(A+4*B)-3000*max 0 (A-8*r)
end E612.Ibis
