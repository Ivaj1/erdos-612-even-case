import LargePort
import BoxPorts
namespace E612.Lane
open Large
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}

def tests (r t p q w x b : Int) : Prop :=
  let y := t*(3*r-1)+p-x-b
  let z := b+q-p
  1≤x ∧ x≤r*p ∧ x≤2*(t*(3*r-1)) ∧
  1≤z ∧ z≤r*w ∧ z≤2*(t*(3*r-1)) ∧
  1≤y ∧ y≤2*(t*(3*r-1)) ∧
  q*(x+p-1)+p*y≤2*r*p*q ∧ q*(z+w-1)+w*y≤2*r*w*q

theorem cnt (a : 1≤x) (b : 1≤p) (c : x≤r*p) : num x p≤r := by
  have k := (ceil_spec a b).2.1
  have := Int.lt_of_mul_lt_mul_right (Int.lt_of_lt_of_le k c) (show 0≤p by omega)
  omega

theorem bond (a : 1≤x) (b : 1≤p) (c : 1≤y) (d : 1≤q)
    (h : q*(x+p-1)+p*y≤2*r*p*q) : num x p+num y q≤2*r := by
  have k := Int.mul_le_mul_of_nonneg_left (ceil_spec a b).2.2.2 (show 0≤q by omega)
  have m := Int.mul_lt_mul_of_pos_left (ceil_spec c d).2.1 (show 0<p by omega)
  have z : (num x p+num y q-1)*(p*q)<2*r*(p*q) := by grind
  have := Int.lt_of_mul_lt_mul_right z (Int.le_of_lt (Int.mul_pos b d))
  omega

theorem step (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (e : tests r t p q w x b) :
    Walk r t x b (x+w-q) (b+q-p) (p+q+w-3*t) := by
  let y := t*(3*r-1)+p-x-b
  let z := b+q-p
  obtain ⟨a,b1,c,d,e1,f,h,g,j,k⟩ := e
  have nx := cnt a hp b1
  have nz := cnt d hw e1
  have xy := bond a hp h hq j
  have zy := bond d hw h hq k
  have := (ceil_spec a hp).1
  have fx : Good r t ⟨x,p,num x p⟩ := basic a hp c (by omega)
  have fz : Good r t ⟨z,w,num z w⟩ := basic d hw f (by unfold z;omega)
  have fy : Good r t ⟨y,q,num y q⟩ := basic h hq g (by unfold y;omega)
  have ux : Port r t x b ⟨x,p,num x p⟩ := ⟨rfl,fx,.inl nx⟩
  have uz : Port r t z (x+w-q) ⟨z,w,num z w⟩ := ⟨rfl,fz,.inl nz⟩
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

theorem series (hp : 1≤p) (hq : 1≤q) (hw : 1≤w) (hn : 1≤n)
    (hx : R=x-n*(q-w)) (hb : z=b+n*(q-p))
    (e : ∀ i, 0≤i → i<n → tests r t p q w (x-i*(q-w)) (b+i*(q-p))) :
    Walk r t x b R z (n*(p+q+w-3*t)) := by
  obtain ⟨a,f⟩ : ∃ a : Nat, n=(a:Int)+1 := ⟨(n-1).toNat,by omega⟩
  induction a generalizing n x b with
  | zero =>
    have u := e 0 (by omega) (by omega)
    rw [Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.add_zero] at u
    rw [show n=1 by omega,Int.one_mul] at hx hb ⊢
    rw [show R=x+w-q by omega,show z=b+q-p by omega]
    exact step hp hq hw u
  | succ a ih =>
    have u := e 0 (by omega) (by omega)
    rw [Int.zero_mul,Int.zero_mul,Int.sub_zero,Int.add_zero] at u
    have s := step hp hq hw u
    have v := ih (n:=n-1) (x:=x+w-q) (b:=b+q-p) (by omega)
      (by rw [Int.sub_mul,Int.one_mul];omega) (by rw [Int.sub_mul,Int.one_mul];omega)
      (by
        intro i lo hi
        have z := e (i+1) (by omega) (by omega)
        rw [Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul] at z
        rw [show x+w-q-i*(q-w)=x-(i*(q-w)+(q-w)) by omega,
          show b+q-p+i*(q-p)=b+(i*(q-p)+(q-p)) by omega]
        exact z) (by omega)
    rw [show n*(p+q+w-3*t)=p+q+w-3*t+(n-1)*(p+q+w-3*t) by grind]
    exact s.join v
end E612.Lane
