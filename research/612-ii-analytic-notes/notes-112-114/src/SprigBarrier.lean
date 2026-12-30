import SprigWave
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

open Alder (Data cut plus minus raw later mapped inside shift periodicList)

theorem obstruction (hr : 256≤r) (size : 407*(m:Int)+23≤r)
    (lo : 1≤m) (k0 : 5*k≤m) :
    ∃ w, Data r 9 w ∧ Alternate r w ∧ (∀ i,w (i+(6*m+6))=w i) ∧
    total (minus (raw r w)) 3 (6*m)=m*(3*r-8) ∧
    total (plus (raw r w)) 3 (6*m)=m*(5*r+16) ∧
    total (plus (raw r w)) (3+6*k) (6*(m-2*k))=(m-2*k:Nat)*(5*r+16) ∧
    ¬cut (later (raw r w)) 1 (6*k) (6*(m-2*k)) (6*k) := by
  have y:=circle hr size lo
  obtain ⟨w,g,p,e⟩:=periodicList hr (by simp [cycle,first]) y
  obtain ⟨x,l,q⟩:=money hr size (show 0+m≤m by omega)
  have len : (cycle r m).length=6*m+6:=by simp only [cycle,List.length_append,x];simp [first,last];omega
  have alt:=alternate (whole hr size lo) len p e
  rw [len] at p
  let xs:=first r m
  let zs:=last r m
  have b:=inside w (supply r) xs (band r m 0 m) zs e
  have d:=inside w (bill r) xs (band r m 0 m) zs e
  rw [x,q,show xs.length=2 by rfl] at b
  rw [x,l,show xs.length=2 by rfl] at d
  have f : (fun j=>supply r (w j))=minus (raw r w) := by
    funext j;simp [minus,supply,raw];omega
  rw [f] at b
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
  have a2 : (Y.map (bill r)).sum=(m-2*k:Nat)*(5*r+16):=a0.2.1
  rw [u,a1,a2] at c
  change total (plus (raw r w)) _ _=_ at c
  refine ⟨w,g,alt,p,b,d,?_,?_⟩
  · rwa [show 3+6*k=2+6*k+1 by omega]
  unfold cut
  rw [show plus (later (raw r w))=later (plus (raw r w)) by rfl,
    show minus (later (raw r w))=later (minus (raw r w)) by rfl,Alder.shift,Alder.shift,
    show 1+6*k+2=2+6*k+1 by omega,show 6*k+6*(m-2*k)+6*k=6*m by omega,c,b]
  have h : ((m-2*k:Nat):Int)=m-2*(k:Int):=by omega
  have :=Int.mul_nonneg (show 0≤(m:Int)-5*(k:Int) by omega) (show 0≤r by omega)
  rw [h]
  grind
end E612.Sprig
