import RillStack
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness

structure Sheet (r b θ : Int) where
  A : Int
  B : Int
  u : Int
  v : Int
  n : Int
  req : List Claim
  m : Mix r b A B u v n
  limit : raster B≤grade r b
  good : Proper r b θ u v n B req
  size : ∀ t∈req, t.lead≤11000 ∧ t.loss≤16000
  fst : Cover
  snd : Cover
  trd : Cover
  a : Guard fst req 49 5000 A B θ
  i : Guard snd req 43 2800 A B θ
  c : Guard trd req 25 0 A B θ

variable (S : Sheet r b θ)

def Sheet.up (S : Sheet r b θ) (j : Int) :=
  max (-11000) (max (-(S.fst.slope S.u S.v S.n j))
       (max (-(S.snd.slope S.u S.v S.n j)) (-(S.trd.slope S.u S.v S.n j))))
def Sheet.down (S : Sheet r b θ) (j : Int) :=
  min 16000 (min (S.fst.slope S.u S.v S.n j+5000)
       (min (S.snd.slope S.u S.v S.n j+2800) (S.trd.slope S.u S.v S.n j)))

theorem claim (t : Claim) (e : t∈S.req) (h : t.src.covers S.u S.v S.n j) :
    S.up j≤ -t.lead ∧ t.loss≤S.down j := by
  have :=S.size _ e
  have :=protect _ S.a S.m t e h
  have :=protect _ S.i S.m t e h
  have :=protect _ S.c S.m t e h
  unfold Sheet.up Sheet.down;omega

theorem bounds (j : Int) :
    -11000≤S.up j ∧ S.up j≤raster S.B ∧ 0≤S.down j ∧ S.down j≤16000 := by
  have : 0≤raster S.B := by unfold raster;split <;>first|omega|split <;>omega
  have :=bottom (u:=S.u) (v:=S.v) (n:=S.n) (j:=j) _ S.a
  have :=bottom (u:=S.u) (v:=S.v) (n:=S.n) (j:=j) _ S.i
  have :=bottom (u:=S.u) (v:=S.v) (n:=S.n) (j:=j) _ S.c
  unfold Sheet.up Sheet.down;omega

theorem localPay (a : 0<k) (e : Fit (k*r) (k*b) (k*j) y p q w) :
    Pay θ (S.up j) (S.down j) p q w := by
  have sg : 0≤2*q-p-w :=by have :=e.hq;have :=e.top;omega
  rcases S.good.2.2 _ _ _ _ _ _ a e with t|⟨t,h,v,g⟩
  · have :=bounds S j;exact payUp sg t (by omega) (by omega)
  exact payUp sg g (claim S t h v).1 (claim S t h v).2

theorem make (s : Shift r b) (p : Price r b θ) (S : Sheet r b θ) :
    Nonempty (Rule r b θ) := by
  refine ⟨⟨primitive S.up,primitive S.down,s,p,?_,?_,?_⟩⟩
  · intro j u v
    rw [exactDiff _ u,exactDiff _ u]
    have :=bounds S j
    have :=S.limit
    refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
    · intro f a
      obtain ⟨t,e,h,m⟩:=S.good.1 j u v f a
      have :=claim S t e h;omega
    intro a
    obtain ⟨t,e,h,m⟩:=S.good.2.1 j u v a
    have :=claim S t e h;omega
  · intro k j y p q w u v
    have z : 0≤j := by
      by_cases a : j<0
      · have :=Int.mul_pos u (show 0< -j by omega);have :=v.low.1;grind
      omega
    rw [exactDiff _ z,exactDiff _ z]
    exact localPay S u v
  intro c d h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨primitive (S.fst.slope S.u S.v S.n),?_,length _ S.a.paid S.m⟩
    intro x u v;rw [exactDiff _ u,exactDiff _ u,exactDiff _ u];unfold Sheet.up Sheet.down;omega
  · refine ⟨primitive (S.snd.slope S.u S.v S.n),?_,length _ S.i.paid S.m⟩
    intro x u v;rw [exactDiff _ u,exactDiff _ u,exactDiff _ u];unfold Sheet.up Sheet.down;omega
  refine ⟨primitive (S.trd.slope S.u S.v S.n),?_,length _ S.c.paid S.m⟩
  intro x u v;rw [exactDiff _ u,exactDiff _ u,exactDiff _ u];unfold Sheet.up Sheet.down;omega

def universal := ∀ r b θ, Shift r b → Price r b θ → Nonempty (Sheet r b θ)

theorem descend (h : universal) : scalar := by
  intro r b θ e p
  obtain ⟨S⟩:=h _ _ _ e p
  exact make e p S
end E612.Rill
