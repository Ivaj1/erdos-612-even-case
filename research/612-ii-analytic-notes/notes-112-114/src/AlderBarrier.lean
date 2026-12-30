import AlderCircle
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

theorem mapped (w : Nat → Pt) (f : Pt → Int) (ys : List Pt)
    (e : ∀ j, ∀ h:j<ys.length, w (i+j)=ys[j]) :
    total (fun j=>f (w j)) i ys.length=(ys.map f).sum := by
  induction ys generalizing i with
  | nil => simp [total]
  | cons y ys ih =>
    have x:=e 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at x
    rw [List.length_cons,total,List.map_cons,List.sum_cons,x,ih]
    intro j h
    have :=e (j+1) (by simp;exact h)
    simpa [show i+1+j=i+(j+1) by omega] using this

theorem inside (w : Nat → Pt) (f : Pt → Int) (xs ys zs : List Pt)
    (e : ∀ j, ∀ h:j<(xs++ys++zs).length, w (j+1)=(xs++ys++zs)[j]) :
    total (fun j=>f (w j)) (xs.length+1) ys.length=(ys.map f).sum := by
  apply mapped
  intro j h
  have a:=e (xs.length+j) (by simp;omega)
  rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by omega)] at a
  simpa [show xs.length+1+j=xs.length+j+1 by omega] using a

theorem obstruction (hr : 256≤r) (size : 256*(m:Int)≤r)
    (lo : 1≤m) (k0 : 14*k≤m) :
    ∃ w, Data r 9 w ∧ (∀ i,w (i+(6*m+4))=w i) ∧
    total (minus (raw r w)) 3 (6*m)=m*(6*r-5) ∧
    total (plus (raw r w)) 3 (6*m)=m*(7*r+18) ∧
    ¬cut (later (raw r w)) 1 (6*k) (6*(m-2*k)) (6*k) := by
  have y:=circle hr size lo
  obtain ⟨w,g,p,e⟩:=periodicList hr (by simp [cycle]) y
  obtain ⟨x,l,q⟩:=money hr size (show 0+m≤m by omega)
  have len : (cycle r m).length=6*m+4:=by simp only [cycle,List.length_append,x];simp;omega
  rw [len] at p
  let xs:=[headD r,left r m 0]
  let zs:=[right r m m,tailD r m]
  have b:=inside w (supply r) xs (band r m 0 m) zs e
  have d:=inside w (bill r) xs (band r m 0 m) zs e
  rw [x,q,show xs.length=2 by rfl] at b
  rw [x,l,show xs.length=2 by rfl] at d
  have f : (fun j=>supply r (w j))=minus (raw r w) := by
    funext j;simp [minus,supply,raw];omega
  rw [f] at b
  refine ⟨w,g,p,b,d,?_⟩
  let X:=xs++band r m 0 k
  let Y:=band r m k (m-2*k)
  let Z:=band r m (k+(m-2*k)) k++zs
  have split : cycle r m=X++Y++Z := by
    have t : band r m 0 m=band r m 0 k++band r m k (m-2*k)++band r m (k+(m-2*k)) k:= by
      have s:=chain r m 0 (k+(m-2*k)) k
      rw [show k+(m-2*k)+k=m by omega,chain r m 0 k (m-2*k),Nat.zero_add,Nat.zero_add] at s
      exact s
    simp only [cycle,X,Y,Z,xs,zs,t,List.append_assoc]
  rw [split] at e
  have c:=inside w (bill r) X Y Z e
  have u : X.length=2+6*k:=by rw [show X=xs++band r m 0 k by rfl,List.length_append,
    (money hr size (show 0+k≤m by omega)).1];rfl
  have a0:=money hr size (show k+(m-2*k)≤m by omega)
  have a1 : Y.length=6*(m-2*k):=a0.1
  have a2 : (Y.map (bill r)).sum=(m-2*k:Nat)*(7*r+18):=a0.2.1
  rw [u,a1,a2] at c
  change total (plus (raw r w)) _ _=_ at c
  unfold cut
  rw [show plus (later (raw r w))=later (plus (raw r w)) by rfl,
    show minus (later (raw r w))=later (minus (raw r w)) by rfl,shift,shift,
    show 1+6*k+2=2+6*k+1 by omega,show 6*k+6*(m-2*k)+6*k=6*m by omega,c,b]
  have h : ((m-2*k:Nat):Int)=m-2*(k:Int):=by omega
  have :=Int.mul_nonneg (show 0≤(m:Int)-14*(k:Int) by omega) (show 0≤r by omega)
  rw [h]
  grind
end E612.Alder
