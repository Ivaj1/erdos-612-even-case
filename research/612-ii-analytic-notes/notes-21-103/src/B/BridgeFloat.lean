import BridgeSplit
namespace E612.Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}

theorem payFlex (s : Word T r a u) (h : Flex α β T r a u M g) (n : Nat) :
    amount M r g n-amount M r g (n+3) ≤ payL M T r a u n+drawN α M T r a u n+drawD β M T r a u n+payR M T r a u n := by
  have t := s.triple n
  have b := s.triple (n+1)
  have c := s.triple (n+2)
  have e1 := mass t s.hr (s.hu n)
  have e2 := mass b s.hr (s.hu (n+1))
  have e3 := mass c s.hr (s.hu (n+2))
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c e2 e3
  by_cases l : M n
  · by_cases f : M (n+3)
    · have v := Rat.mul_le_mul_of_nonneg_left ((h n).1 l f) (scaling s.hr).2.2
      have h0 := congrArg (fun i : Int => (i:Rat)*eps r) b
      have hb := (scaling s.hr).2.1
      have := congrArg (fun t => t*eps r) h0
      have := congrArg (fun t => t*((u (n+1):Rat)+u (n+2)+u (n+3)-3*T)) hb
      have := congrArg (fun t => t*((u (n+1):Rat)+u (n+2)+u (n+3)-3*T)*eps r) hb
      have := congrArg (fun t => t*(T:Rat)) hb
      have := congrArg (fun t => t*(T:Rat)*eps r) hb
      have paid : rate r*g n-rate r*g (n+3)≤U r (a (n+1)) (u (n+1))+U r (a (n+2)) (u (n+2))+U r (a (n+3)) (u (n+3)) := by
        unfold rate cost at v
        unfold rate U X;grind
      simp only [amount,payL,payR,drawN,drawD,ite_eq_left l,ite_eq_left f,E,edge]
      grind
    have v := (h n).2.1 l f
    simp only [amount,payL,payR,drawN,drawD,ite_eq_left l,ite_eq_right f,E,edge]
    unfold part edge at v
    grind
  by_cases f : M (n+3)
  · have v := (h n).2.2 l f
    simp only [amount,payL,payR,drawN,drawD,ite_eq_right l,ite_eq_left f,E,edge]
    unfold part edge at v
    grind
  simp only [amount,payL,payR,drawN,drawD,ite_eq_right l,ite_eq_right f]
  grind


end E612.Bridge
