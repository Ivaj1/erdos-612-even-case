import FirToll
namespace E612.Fir
open Large
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}

def tests (r t p q w x b : Int) : Prop :=
  let y := t*(3*r-1)+p-x-b
  let z := b+q-p
  1≤x ∧ x≤r*p ∧ x≤2*(t*(3*r-1)) ∧
  1≤z ∧ z≤r*w ∧ z≤2*(t*(3*r-1)) ∧
  1≤y ∧ y≤2*(t*(3*r-1)) ∧
  fits r x y p q ∧ fits r z y w q ∧ p+w≤q

theorem step (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (e : tests r t p q w x b) :
    Walk r t x b (x+w-q) (b+q-p) (p+q+w-3*t) := by
  let y := t*(3*r-1)+p-x-b
  let z := b+q-p
  obtain ⟨a,b1,c,d,e1,f,h,g,j,k,dom⟩ := e
  have nx := Lane.cnt a hp b1
  have nz := Lane.cnt d hw e1
  have xy := beside a hp h (by omega) j
  have zy := beside d hw h (by omega) k
  have := (ceil_spec a hp).1
  have fx : Good r t ⟨x,p,num x p⟩ := basic a hp c (by omega)
  have fz : Good r t ⟨z,w,num z w⟩ := basic d hw f (by unfold z;omega)
  have cy : num y q≤2*r := by have m:=xy.cap;simp only at m;unfold y;omega
  have fy : Good r t ⟨y,q,num y q⟩ := basic h hq g cy
  have ux : Port r t x b ⟨x,p,num x p⟩ := ⟨rfl,fx,.inl nx⟩
  have uz : Port r t z (x+w-q) ⟨z,w,num z w⟩ := ⟨rfl,fz,.inl nz⟩
  refine ⟨_,_,ux,uz,?_⟩
  intro L U hl hu
  have a1 : Check r t L ⟨x,p,num x p⟩ ⟨y,q,num y q⟩ := by
    refine ⟨fx,by rw [hl.1];change b+x+y=t*(3*r-1)+p;unfold y;omega,?_⟩
    rw [ux.zero hl,Int.add_zero];exact xy.fst
  have l : Birch.Local r t ⟨x,p,num x p⟩ ⟨y,q,num y q⟩ ⟨z,w,num z w⟩ :=
    ⟨fx,fy,fz,by change x+y+z=t*(3*r-1)+q;unfold y z;omega,xy,zy.rev⟩
  have a2 : Check r t ⟨x,p,num x p⟩ ⟨y,q,num y q⟩ ⟨z,w,num z w⟩ := by
    apply (Birch.testAt l).mpr
    apply Int.le_of_not_gt
    intro bad
    have u:=(Birch.shortage l bad).2;simp only at u;omega
  have a3 : Check r t ⟨y,q,num y q⟩ ⟨z,w,num z w⟩ U := by
    refine ⟨fz,by rw [hu.1];change y+z+(x+w-q)=t*(3*r-1)+w;unfold y z;omega,?_⟩
    rw [uz.zero hu,Int.add_zero];exact zy.fst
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
end E612.Fir
