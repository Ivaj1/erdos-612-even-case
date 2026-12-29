import JettyForm
namespace E612.Cove
open Bridge Hill Bank Shore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

abbrev Key := Int × Int
def keys (left : Bool) : List Key := (List.range 104).flatMap fun (i : Nat) =>
  (List.range (if left then 13 else 7)).map fun (j : Nat) => ((i:Int)+14,(j:Int)+1)

theorem keyLength (l : List Nat) (k : Nat) :
    (l.flatMap fun (i : Nat) => (List.range k).map fun (j : Nat) => ((i:Int)+14,(j:Int)+1)).length=l.length*k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,List.length_cons,Nat.add_mul]
    omega

theorem lengths : (keys true).length=1352 ∧ (keys false).length=728 := by
  unfold keys
  rw [keyLength,keyLength,List.length_range]
  decide

theorem keymem {v : Bool} :
    (q,p)∈keys v ↔ 14≤q ∧ q<118 ∧ 1≤p ∧ (if v then p≤13 else p≤7) := by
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
  hits (fun e=>fit r e.1 A B e.2) (keys true)+hits (fun e=>¬fit r e.1 B A e.2) (keys false)+(if 2≤B then 1 else 0)

theorem cap (r A B : Int) : level r A B≤2081 := by
  have :=countBound (fun e : Key=>fit r e.1 A B e.2) (keys true)
  have :=countBound (fun e : Key=>¬fit r e.1 B A e.2) (keys false)
  have := lengths;unfold level;split <;> omega

theorem moving (hr : 16≤r) (ha : 1≤C) (hb : 1≤B) (x : C≤A) (y : B≤D) :
    level r A B≤level r C D ∧ (level r A B=level r C D →
      (∀ q p, (q,p)∈keys true → fit r q C D p → fit r q A B p) ∧
      (∀ q w, (q,w)∈keys false → fit r q B A w → fit r q D C w) ∧ (2≤D → 2≤B)) := by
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
  have : (if 2≤B then 1 else 0 : Nat)≤(if 2≤D then 1 else 0 : Nat) := by
    split <;> split <;> omega
  unfold level
  refine ⟨by omega,fun h=>⟨fun q p v=>h2 (by omega) _ v,?_,?_⟩⟩
  · intro q w v g
    apply Classical.byContradiction
    intro f
    exact t2 (by omega) _ v f g
  intro u
  by_cases b : 2≤B
  · exact b
  rw [ite_eq_left u,ite_eq_right b] at h;omega
end E612.Cove
