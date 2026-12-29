import LakeEntry
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

structure Front (r A B X Y h : Int) : Prop where
  start : 1≤B ∧ B≤A ∧ sector r A B
  stop : 1≤Y ∧ Y≤X ∧ sector r X Y
  price : 0≤h ∧ (h=0 → X=A ∧ Y=B) ∧ (0<h → X+2≤A+h)
  transfer : 12*(A+10*B)-pay r A h≤12*(X+10*Y)
  reach : 26*h≥11*(X-Y-(A-B))
  other : Bank.F r X-Bank.F r A≤360*h ∧
    Bank.F r X-Bank.F r A+180*(Bank.T r X Y-Bank.T r A B)≤360*h

theorem reach (b : 1≤B) (v : sector r A B)
    (t : Below r A B X Y M N h) :
    1≤Y ∧ sector r X Y ∧ (0<M → X+2≤A+M) := by
  induction t with
  | stop => exact ⟨b,v,by omega⟩
  | move a c s t ih =>
    obtain ⟨e,j,_⟩ := ih s.hz s.finish
    have := horizontal s.toStep a;have := s.right;have := walk t
    exact ⟨e,j,by omega⟩

theorem entry (b : 1≤B) (v : sector r A B) (t : Below r A B X Y h N h)
    (o : h=0 → X=A ∧ Y=B) : Front r A B X Y h := by
  obtain ⟨i,j,k⟩ := reach b v t
  have g := forget t
  have l := carry g
  exact ⟨⟨b,(Bank.ends g).1,v⟩,⟨i,(Bank.ends g).2.1,j⟩,⟨(roof t).1,o,k⟩,
    (prepaid t).2,(propagation g).1,l.1,l.2.1⟩

structure Back (r X Y C D k : Int) : Prop where
  slope : 0≤k ∧ 26*k≤11*(X-Y-(C-D)) ∧ Bank.F r C+360*k≤Bank.F r X
  credit : 12*(X+10*Y)+pay r C k≤12*(C+10*D)
  head : (X=C ∧ Y=D ∧ k=0) ∨ (toll r X Y=0 ∧ X+Y≤13*(r-1)-2)
  bands : ∃ i, i+index r X Y≤67 ∧ Plot r X Y C D k i

theorem back {i : Nat} (s : Descent r X Y C D k N i) : Back r X Y C D k := by
  have f := descent s
  have t := forget f.1
  have d := drop f.1
  rw [Int.neg_neg] at d
  have := propagation t;have := (carry t).1
  obtain ⟨n,g⟩ := plot s
  refine ⟨⟨f.2.1,by omega,by omega⟩,d.2.1,?_,n,count g,g⟩
  cases s with
  | stop => left;omega
  | move e _ =>
    right
    have q0 := first e
    obtain ⟨_,_,_,w,_⟩ := e.step
    have := (Shore.capExact w (by omega)).2
    have := w.left;have := lowTotal w.toStep (by omega)
    exact ⟨free w.toStep (by omega),by omega⟩
end E612.Lake
