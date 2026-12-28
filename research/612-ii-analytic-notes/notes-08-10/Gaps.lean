import Residues
/-! A cyclic distance theorem. Take every cut of small sum, even if not
   incident to an underweight step. Every short gap is automatically paid. -/
namespace E612.Excursion
open Ledger HalfCore
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r : Int} {a u : HalfCore.Seq} {j k h n : Nat}

def small (r : Int) (a : HalfCore.Seq) (j : Nat) :=
  3*S a j≤25*r-50 ∧ 10*S a j≤81*r+109

theorem add (r : Int) (a : HalfCore.Seq) (j h k : Nat) :
    G r a j (h+k)=G r a j h+G r a (j+h) k := by
  unfold G E
  rw [join,show j+1+h=j+h+1 by omega,show j+(h+k)=j+h+k by omega,
      show ((h+k:Nat):Int)=(h:Int)+(k:Int) by omega]
  grind

theorem tricho (n : Nat) :
    (∃ k,n=3*k) ∨ (∃ k,n=3*k+1) ∨ (∃ k,n=3*k+2) := by
  have := Nat.mod_add_div n 3
  have := Nat.mod_lt n (by decide : 0<3)
  by_cases h : n%3=0
  · exact .inl ⟨n/3,by omega⟩
  by_cases u : n%3=1
  · exact .inr (.inl ⟨n/3,by omega⟩)
  exact .inr (.inr ⟨n/3,by omega⟩)

theorem toll (s : Word r a u) (neg : G r a j n<0) :
    78*(231*r-112)<13*(208*((n:Int)+1)+63*(S a j+S a (j+n))) := by
  have t : T a j n≤21*(S a j+S a (j+n)) := by
    have := s.ha (j+1)
    have := s.ha (j+n)
    unfold T S D
    omega
  have l : R a j n≤21*(S a j+S a (j+n)) := by
    have := s.ha (j+1)
    have := s.ha (j+n)
    have := s.ha (j+n+1)
    have := s.ha j
    unfold R S D
    omega
  have := s.hr
  have := s.hu j
  have hu := s.hu (j+1)
  rw [show j+1+1=j+2 by omega] at hu
  obtain ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩ := tricho n
  · subst n
    obtain ⟨_,_,_,m⟩ := phaseZero s neg
    omega
  · subst n
    have := phaseOne s neg
    omega
  · subst n
    have := phaseTwo s neg
    omega

theorem distance (s : Word r a u) (neg : G r a j n<0)
    (l : small r a j) (f : small r a (j+n)) :
    84*r+305<52*(n:Int) ∧ 47502*r-292942<27040*(n:Int) := by
  have := toll s neg
  unfold small at *
  omega

theorem split (s : Word r a u) (neg : G r a j n<0)
    (l : small r a j) (f : small r a (j+n)) :
    ∃ i t, j≤i ∧ i+t≤j+n ∧ small r a i ∧ small r a (i+t) ∧ G r a i t<0 ∧
      84*r+305<52*(t:Int) ∧ 47502*r-292942<27040*(t:Int) ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    by_cases g : ∃ m, j<m ∧ m<j+n ∧ small r a m
    · obtain ⟨m,h0,h1,w⟩ := g
      let x := m-j
      let y := n-x
      have h2 : m=j+x := by unfold x; omega
      have h3 : n=x+y := by unfold y; omega
      have h4 : G r a j n=G r a j x+G r a m y := by
        conv => lhs; rw [h3,add,←h2]
      by_cases v : G r a j x<0
      · obtain ⟨i,t,s1,s2,s3⟩ := ih x (by omega) v l (by rwa [←h2])
        exact ⟨i,t,s1,by omega,s3⟩
      obtain ⟨i,t,s1,s2,s3⟩ := ih y (by omega) (j:=m) (by omega) w
        (by rw [show m+y=j+n by omega]; exact f)
      exact ⟨i,t,by omega,by omega,s3⟩
    obtain ⟨h,w⟩ := distance s neg l f
    exact ⟨j,n,by omega,by omega,l,f,neg,h,w,fun m x y v => g ⟨m,x,y,v⟩⟩

theorem convert (a : HalfCore.Seq) (n : Nat) :
    Cycle.sum n (Cycle.widths a)=(total a 0 n:Rat) := by
  induction n with
  | zero => simp [Cycle.sum,total]
  | succ n ih =>
    rw [Cycle.succ,ih,join a 0 n 1]
    simp [total,Cycle.widths,Rat.intCast_add]

theorem critical (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    ∃ j, small r a j ∧ 56*r+56≤3*a (j+2) ∧ 189*r-90<10*a (j+2) ∧
      14≤u (j+2) ∧ u (j+1)+u (j+2)+u (j+3)<27 := by
  have b : Cycle.sum n (Cycle.widths a)<(n:Rat)*9*r := by
    rw [convert]
    have := Rat.intCast_lt_intCast.mpr bad
    grind
  obtain ⟨j,l,f,m,y,y'⟩ := Cycle.forced s pa pu b
  have t := s.triple j
  have w := s.triple (j+1)
  have c := s.triple (j+2)
  have v := Ledger.pair s (j+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at w c v
  have z : Seams.Step r (a j) (a (j+1)) (a (j+2)) (a (j+3)) (a (j+4))
        (u (j+1)) (u (j+2)) (u (j+3)) :=
    ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu j,s.hu (j+1),s.hu (j+2),
      w,by omega,by omega,Ledger.pair s j,by grind,l,f⟩
  have u0 := (Seams.peak z m).1
  have z0 := s.hu (j+2)
  rw [show j+2+1=j+3 by omega] at z0
  refine ⟨j,?_,y',y,u0,m⟩
  unfold small S
  omega

theorem round (pa : per n a) (j : Nat) :
    E r a j n=total a 0 n-9*r*n ∧ G r a j n=26*(total a 0 n-9*r*n) ∧
    S a (j+n)=S a j ∧ T a j n=26*S a j ∧ R a j n=26*S a j := by
  unfold G E T R D S
  simp only [around pa,show j+n+1=j+1+n by omega,pa j,pa (j+1)]
  grind

theorem escape (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    ∃ i t, t≤n ∧ small r a i ∧ small r a (i+t) ∧ G r a i t<0 ∧
      84*r+305<52*(t:Int) ∧ 47502*r-292942<27040*(t:Int) ∧
      ∀ m, i<m → m<i+t → ¬small r a m := by
  obtain ⟨j,l,_⟩ := critical s pa pu bad
  obtain ⟨_,h,q,_⟩ := round (r:=r) pa j
  have f : small r a (j+n) := by unfold small; rw [q]; exact l
  obtain ⟨i,t,w,v,z⟩ := split s (j:=j) (n:=n) (by omega) l f
  exact ⟨i,t,by omega,z⟩
end E612.Excursion
