import LaneJoin
namespace E612.Gulf
open Large
set_option maxHeartbeats 8500000
set_option linter.unusedVariables false
variable {r t n P p w b H e C D j K a h x y z m u v X Z s l q A B k F J : Int}

theorem step (hp : 1≤p) (hq : 1≤q) (hw : 1≤w) (lo : 1≤K) (hi : K≤r)
    (sx : 1≤x ∧ x≤K*p ∧ x≤2*(t*(3*r-1)))
    (sz : 1≤b+q-p ∧ b+q-p≤K*w ∧ b+q-p≤2*(t*(3*r-1)))
    (sy : 1≤t*(3*r-1)+p-x-b ∧ t*(3*r-1)+p-x-b≤(2*r-K)*q ∧
      t*(3*r-1)+p-x-b≤2*(t*(3*r-1))) :
    Walk r t x b (x+w-q) (b+q-p) (p+q+w-3*t) := by
  let y := t*(3*r-1)+p-x-b
  let z := b+q-p
  have nx := Lane.cnt sx.1 hp sx.2.1
  have nz := Lane.cnt sz.1 hw sz.2.1
  have ny := Lane.cnt sy.1 hq sy.2.1
  have xy : num x p + num y q ≤ 2*r := by unfold y;omega
  have zy : num z w + num y q ≤ 2*r := by unfold z y;omega
  have fx : Good r t ⟨x,p,num x p⟩ := basic sx.1 hp sx.2.2 (by omega)
  have fz : Good r t ⟨z,w,num z w⟩ := basic sz.1 hw sz.2.2 (by unfold z;omega)
  have fy : Good r t ⟨y,q,num y q⟩ := basic sy.1 hq sy.2.2 (by unfold y;omega)
  have ux : Port r t x b ⟨x,p,num x p⟩ := ⟨rfl,fx,.inl (by simp only;omega)⟩
  have uz : Port r t z (x+w-q) ⟨z,w,num z w⟩ := ⟨rfl,fz,.inl (by simp only;unfold z;omega)⟩
  refine ⟨_,_,ux,uz,?_⟩
  intro L U hl hu
  have a1 := exactEdge fx hl.2.1 fy (ux.bond hl) xy (by
    rw [hl.1]; change b+x+y=t*(3*r-1)+p; unfold y;omega)
  have a2 := exactEdge fy fx fz (by rw [Int.add_comm];exact xy) (by rw [Int.add_comm];exact zy)
    (by change x+y+z=t*(3*r-1)+q;unfold y z;omega)
  have a3 := exactEdge fz fy hu.2.1 zy (uz.bond hu)
    (by rw [hu.1];change y+z+(x+w-q)=t*(3*r-1)+w;unfold y z;omega)
  rw [show p+q+w-3*t=p-t+(q-t)+(w-t) by omega]
  exact ((Segment.one a1).join (.one a2)).join (.one a3)


def Cap (r t H K p X : Int) : Prop :=
  1≤p ∧ H≤X ∧ 1≤K ∧ K≤r ∧ X≤K*p ∧ p≤X ∧
  t*(3*r-1)+p-X-H≤(2*r-K)*(p+X-H)

theorem apex (hh : 1≤H) (d : X+H≤t*(3*r-1)) (c : Cap r t H K p X) :
    Walk r t X H H X (3*p+X-H-3*t) := by
  unfold Cap at c
  have a := step (p:=p) (w:=p) (q:=p+X-H) (K:=K) (x:=X) (b:=H)
    (t:=t) (r:=r) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show X+p-(p+X-H)=H by omega,show H+(p+X-H)-p=X by omega,
    show p+(p+X-H)+p-3*t=3*p+X-H-3*t by omega] at a
  exact a

theorem pairGap (s : Seat.Setup r t P H b)
    (a : 0≤n) (link : X+Z+(P-1)*n=b)
    (v : b-X≤(2*r-H)*P) (u : b-Z≤(2*r-H)*P)
    (loss : 2*(1-t+(2*P+1-3*t)*n)+A+B<0)
    (arm : Walk r t X H H X A) (other : Walk r t Z H H Z B) : Counter r t := by
  obtain ⟨U,V,i,j,g⟩ := arm
  obtain ⟨W,Y,k,l,f⟩ := other
  have r0 := s.hr;have h0 := s.hh;have h1 := s.bound;have e := s.high
  have w : ∀ a, Port r t H a (Seat.seat H) := by
    intro a
    unfold Port Good
    simp [Seat.seat]
    omega
  have hX : ∀ {a T}, Port r t a H T → Seat.endOK r t H T := by
    intro a T z
    exact ⟨z.2.1,by have := z.2.2;omega⟩
  have q := Seat.bridge (n:=n.toNat) s (hX j) (hX k) (by rw [j.1];omega) (by rw [k.1];omega)
    (by rw [j.1,k.1,Int.toNat_of_nonneg a];omega)
  have z := Seat.bridge (n:=n.toNat) s (hX l) (hX i) (by rw [l.1];omega) (by rw [i.1];omega)
    (by rw [l.1,i.1,Int.toNat_of_nonneg a];omega)
  rw [Int.toNat_of_nonneg a] at q z
  exact (((((g _ _ (w _) (w _)).join q).join (f _ _ (w _) (w _))).join z).closed (by omega)).counter
end E612.Gulf
