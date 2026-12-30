import LindenExact
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

def Route (r t x b y z c : Int) : Prop :=
  (y=x ∧ z=b ∧ c=0) ∨ Walk r t x b y z c

theorem Route.join (a : Route r t x b y z c) (d : Route r t y z A B f) :
    Route r t x b A B (c+f) := by
  rcases a with ⟨rfl,rfl,rfl⟩|e
  · rwa [Int.zero_add]
  rcases d with ⟨rfl,rfl,rfl⟩|u
  · rw [Int.add_zero];exact .inr e
  exact .inr (e.join u)

theorem many (hp : 1≤p) (hq : 1≤q) (hw : 1≤w) (hn : 0≤n)
    (hx : R=x-n*(q-w)) (hb : z=b+n*(q-p))
    (v : ∀ i, 0≤i → i<n → Fir.tests r t p q w (x-i*(q-w)) (b+i*(q-p))) :
    Route r t x b R z (n*(p+q+w-3*t)) := by
  by_cases a : n=0
  · subst n
    simp only [Int.zero_mul,Int.add_zero,Int.sub_zero] at *
    exact .inl ⟨hx,hb,rfl⟩
  exact .inr (Fir.series hp hq hw (by omega) hx hb v)

theorem bend (a : Route r t x b y z c) (d : Walk r t y z z y f) :
    Walk r t x b b x (c+f+c) := by
  rcases a with ⟨rfl,rfl,rfl⟩|e
  · rwa [Int.zero_add,Int.add_zero]
  exact (e.join d).join e.rev

theorem finish (s : Seat.Setup r t P H b) (a : 0≤n) (link : 2*(D+H)+(P-1)*n=b)
    (v : b-(D+H)≤(2*r-H)*P) (z : 1-t+(2*P+1-3*t)*n+c= -3)
    (arm : Walk r t (D+H) H H (D+H) c) : Exact r t 1 := by
  obtain ⟨X,Y,m,u,h⟩ := arm
  have r0 := s.hr;have h0 := s.hh;have h1 := s.bound;have e := s.high
  have w0 : Port r t H (D+H) (Seat.seat H) := by
    unfold Port Good
    simp [Seat.seat]
    omega
  have hX : Seat.endOK r t H X := by unfold Seat.endOK;exact ⟨m.2.1,by have := m.2.2;omega⟩
  have hY : Seat.endOK r t H Y := by unfold Seat.endOK;exact ⟨u.2.1,by have := u.2.2;omega⟩
  have q0 := Seat.bridge (n:=n.toNat) s hY hX (by rw [u.1];omega) (by rw [m.1];omega)
    (by rw [u.1,m.1,Int.toNat_of_nonneg a];omega)
  rw [Int.toNat_of_nonneg a] at q0
  exact turnExact (Segment.join (h _ _ w0 w0) q0) (by omega)

structure Counts where
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
  c8 : Int
structure Noise where
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int

theorem choose (a b : Int) (h : 0<a) : ∃ z e : Int, a*z=b+e ∧ -a≤2*e ∧ 2*e≤a := by
  have g:=Int.emod_add_ediv_mul (b+a/2) a
  have u:=Int.emod_lt_of_pos (b+a/2) h
  have v:=Int.emod_nonneg (b+a/2) (show a≠0 by omega)
  refine ⟨(b+a/2)/a,a/2-(b+a/2)%a,?_,by omega,by omega⟩
  rw [Int.mul_comm];omega


theorem unscale {v : Int} (a : -1000000000000000000000000<1000000000000000000000000*v) :
    0≤v := by omega
end E612.Linden
