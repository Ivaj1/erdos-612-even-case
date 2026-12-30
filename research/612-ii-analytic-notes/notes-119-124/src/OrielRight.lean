import OrielLeft
namespace E612.Oriel
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z : Int}

theorem smallChange (s : Step r L x y z R p q w) (d : m=p+q+w-27) (h : 1≤m) :
    277*(max 0 (w-q)+max 0 (p-q))≤1000*m ∧
    x+tilt r L≤R+tilt r z+18*m := by
  have u:=levels s
  unfold rank at u
  have a:=s.hp;have b:=s.hw;have l:=s.lo;have v:=s.hi
  have j:=wide s
  have k:=deuce s
  have g : 277*(max 0 (w-q)+max 0 (p-q))≤1000*m ∧
      x+max (4*(L-z)) (2*(L-z))≤R+18*m := by omega
  refine ⟨g.1,?_⟩
  unfold tilt;omega

theorem fine (hr : 320≤r) (a b : Int) :
    F r a-F r b≤2742300*max 0 (a-b) := by
  by_cases v : a≤b
  · have :=incline hr v;omega
  have :=incline hr (show b≤a by omega);omega

theorem inc (s : Step r L x y z R p q w) (h : 28≤p+q+w) :
    inside r R z≤inside r x L+9900000*(p+q+w-27) := by
  obtain ⟨e,f⟩:=smallChange s rfl (by omega)
  have l:=s.lo;have b:=s.hi
  have :=fine s.hr R x;have :=fine s.hr L z
  have u : roof r R z≤roof r x L+9900000*(p+q+w-27) := by unfold roof;omega
  unfold inside;omega

theorem ascent (s : Step r L x y z R p q w) (h : 28≤p+q+w) (a : x≤L) (b : z≤R) :
    price r R z-price r x L≤29700000*(r*(p+q+w-27)+9-q) := by
  have u:=exposedTop s.hr b;rw [flip s.hr x L]
  have f:=exposedTop s.hr a
  have g:=smallChange s rfl (by omega)
  have t:=s.lo;have e:=s.hi;have :=fine s.hr R x;have :=fine s.hr L z
  have v:=account (v:=F r R-F r z) (u:=-(F r L-F r x)) s.hr t e (by omega)
  rw [Int.mul_neg] at v
  omega

def capOne (r u : Int) := max 0 (max (412500*u) (18000*(25*u-3*r)))
def capTwo (r u B : Int) := max 0 (412500*(u+max 0 (5*r-4*B)))
theorem caps (r A B : Int) :
    edge r A B=min (capOne r (depth r A B)) (capTwo r (depth r A B) B) := by
  unfold edge capOne capTwo;omega

theorem capChange (hr : 320≤r) (hm : 1≤m) (lo : L=z+p-q) (hi : R=x+w-q)
    (a : p-w≤11*m) (b : p-w+2*max 0 (p-q)≤12*m) :
    edge r R z≤edge r x L+9900000*m := by
  have e : capOne r (depth r R z)≤capOne r (depth r x L)+9900000*m := by
    unfold capOne depth;omega
  have f : capTwo r (depth r R z) z≤capTwo r (depth r x L) L+9900000*m := by
    unfold capTwo depth;omega
  rw [caps,caps r x];omega

theorem cap12 (s : Step r L x y z R p q w) (a : p=14) (b : q=12) (c : w=2) :
    edge r R z≤edge r x L+9900000 := by
  have v:=s.e;rw [a,b] at v
  have l:=s.lo;have g:=s.hi;have t:=s.t;have h:=s.start;have hr:=s.hr
  have u : 5*r≤4*z := by omega
  have e (X Y : Int) (y0 : 5*r≤4*Y) :
      edge r X Y=max 0 (412500*(depth r X Y)) := by unfold edge;omega
  rw [e R z u,e x L (by omega)];unfold depth;omega

theorem cap14 (s : Step r L x y z R p q w) (a : p=13) (b : q=14) (c : w=1) :
    edge r R z≤edge r x L+9900000 := by
  have v:=s.f;rw [c,b] at v
  have l:=s.lo;have g:=s.hi;have t:=s.t;have h:=s.hl;have hr:=s.hr
  have u : 25*depth r R z≤36*r := by unfold depth;omega
  have e (X Y : Int) (h : 25*depth r X Y≤36*r) :
      edge r X Y=max 0 (412500*(depth r X Y)) := by unfold edge;omega
  rw [e R z u,e x L (by unfold depth at *;omega)];unfold depth;omega
end E612.Oriel
