import ShoreSharp
namespace E612.Shoal
open Bridge Hill Bank Shore
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

abbrev Key := Int × Int
def keys (left : Bool) : List Key := (List.range 13).flatMap fun i =>
  (List.range (if left then 13-i else (14-i)/2)).map fun (j : Nat) => ((i:Int)+14,(j:Int)+1)
theorem lengths : (keys true).length=91 ∧ (keys false).length=49 := by decide +kernel

theorem keymem {v : Bool} :
    (q,p)∈keys v ↔ 14≤q ∧ q≤26 ∧ 1≤p ∧ (if v then p+q≤27 else 2*p+q≤28) := by
  unfold keys
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨u,b,_,h,e,f⟩
    cases v <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega
  intro g
  refine ⟨(q-14).toNat,by omega,(p-1).toNat,?_,by omega,by omega⟩
  cases v <;> simp only [Bool.false_eq_true,ite_true,ite_false] at * <;> omega

open Classical in
noncomputable def hits (test : Key → Prop) : List Key → Nat
  | [] => 0
  | k::ks => (if test k then 1 else 0)+hits test ks

theorem countBound (f : Key → Prop) (s : List Key) : hits f s≤s.length := by
  induction s with
  | nil => simp [hits]
  | cons x s ih =>
    rw [hits,List.length_cons]
    split <;> omega

theorem compare (f g : Key → Prop) (s : List Key) (h : ∀ k∈s, f k → g k) :
    hits f s≤hits g s ∧ (hits g s≤hits f s → ∀ k∈s, g k → f k) := by
  induction s with
  | nil => simp [hits]
  | cons x s ih =>
    obtain ⟨a,b⟩:=ih (fun k e => h k (List.mem_cons_of_mem x e))
    have t :=h x (by simp)
    rw [hits,hits]
    simp only [List.mem_cons]
    by_cases v : f x
    · rw [ite_eq_left v,ite_eq_left (t v)]
      refine ⟨by omega,fun j k c g => ?_⟩
      rcases c with rfl|c
      · exact v
      exact b (by omega) k c g
    by_cases w : g x
    · rw [ite_eq_right v,ite_eq_left w];exact ⟨by omega,by omega⟩
    rw [ite_eq_right v,ite_eq_right w]
    refine ⟨by omega,fun j k c r1 => ?_⟩
    rcases c with rfl|c
    · exact False.elim (w r1)
    exact b (by omega) k c r1

noncomputable def level (r A B : Int) :=
  hits (fun e=>fit r e.1 A B e.2) (keys true)+hits (fun e=>¬fit r e.1 B A e.2) (keys false)

theorem cap (r A B : Int) : level r A B≤140 := by
  have :=countBound (fun e : Key=>fit r e.1 A B e.2) (keys true)
  have :=countBound (fun e : Key=>¬fit r e.1 B A e.2) (keys false)
  have := lengths;unfold level;omega

theorem moving (hr : 16≤r) (ha : 1≤C) (hb : 1≤B) (x : C≤A) (y : B≤D) :
    level r A B≤level r C D ∧ (level r A B=level r C D →
      (∀ q p, (q,p)∈keys true → fit r q C D p → fit r q A B p) ∧
      (∀ q w, (q,w)∈keys false → fit r q B A w → fit r q D C w)) := by
  obtain ⟨h1,h2⟩:=compare (fun e => fit r e.1 A B e.2) (fun e => fit r e.1 C D e.2)
    (keys true) (by
      rintro ⟨q,p⟩ v f
      have u:=keymem.mp v
      exact better (enough hr u.1) (by omega) ha x hb (by omega) (Int.le_refl _) (by omega) f)
  obtain ⟨t1,t2⟩:=compare (fun e => ¬fit r e.1 B A e.2) (fun e => ¬fit r e.1 D C e.2)
    (keys false) (by
      rintro ⟨q,p⟩ v f g
      have u:=keymem.mp v
      exact f (better (enough hr u.1) (by omega) hb y ha (by omega) (Int.le_refl _) (by omega) g))
  unfold level
  refine ⟨by omega,fun h=>⟨fun q p v=>h2 (by omega) _ v,?_⟩⟩
  intro q w v g
  apply Classical.byContradiction
  intro f
  exact t2 (by omega) _ v f g
end E612.Shoal
