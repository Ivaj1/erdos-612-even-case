import SlateReach
import SlateTests0
import SlateTests1
import SlateTests2
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def rim (x : Int) :=
  if x=164 ∨ x=170 then (0:Int) else
  if x=173 ∨ x=167 ∨ x=165 then 1 else
  if x=162 ∨ x=168 then 2 else
  if x=171 then 3 else
  if x=161 then 5 else 4

def price (k x : Int) := (5*(x-5)+3)/14-57+(if k<rim x then 1 else 0)

def bounded (F : Int → Int) := ∀ x y b, way x y b → F x-F y≤b

theorem form {F : Int → Int} (h : bounded F) :
    ∃ k : Int, 0≤k ∧ k≤5 ∧ ∀ x, node x → F x=F 164+price k x := by
  have :=h _ _ _ road164to170
  have :=h _ _ _ road170to164
  have :=h _ _ _ road162to168
  have :=h _ _ _ road168to162
  have :=h _ _ _ road173to167
  have :=h _ _ _ road167to165
  have :=h _ _ _ road165to173
  have :=h _ _ _ road160to163
  have :=h _ _ _ road163to166
  have :=h _ _ _ road166to169
  have :=h _ _ _ road169to172
  have :=h _ _ _ road172to160
  have :=h _ _ _ road164to173
  have :=h _ _ _ road173to168
  have :=h _ _ _ road168to171
  have :=h _ _ _ road161to164
  have :=h _ _ _ road171to160
  have :=h _ _ _ road172to161
  have m : ∃ k : Int, 0≤k ∧ k≤5 ∧ (k<1 ↔ F 164<F 173-3) ∧ (k<2 ↔ F 164<F 168-1) ∧
      (k<3 ↔ F 164<F 171-2) ∧ (k<4 ↔ F 164<F 160+2) ∧ (k<5 ↔ F 164<F 161+2) := by
    by_cases h1 : F 164<F 173-3
    · exact ⟨0,by omega⟩
    by_cases h2 : F 164<F 168-1
    · exact ⟨1,by omega⟩
    by_cases h3 : F 164<F 171-2
    · exact ⟨2,by omega⟩
    by_cases h4 : F 164<F 160+2
    · exact ⟨3,by omega⟩
    by_cases h5 : F 164<F 161+2
    · exact ⟨4,by omega⟩
    exact ⟨5,by omega⟩
  obtain ⟨k,s,t,u,v,w,c,d⟩:=m
  refine ⟨k,s,t,?_⟩
  intro x hx
  have e : x=160 ∨ x=161 ∨ x=162 ∨ x=163 ∨ x=164 ∨ x=165 ∨ x=166 ∨ x=167 ∨ x=168 ∨ x=169 ∨ x=170 ∨ x=171 ∨ x=172 ∨ x=173 := by unfold node at hx;omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change F 160=F 164 +((-2)+if k<4 then 1 else 0)
    split <;> omega
  · change F 161=F 164 +((-2)+if k<5 then 1 else 0)
    split <;> omega
  · change F 162=F 164 +((-1)+if k<2 then 1 else 0)
    split <;> omega
  · change F 163=F 164 +((-1)+if k<4 then 1 else 0)
    split <;> omega
  · change F 164=F 164+(0+if k<0 then 1 else 0)
    split <;> omega
  · change F 165=F 164+(0+if k<1 then 1 else 0)
    split <;> omega
  · change F 166=F 164+(0+if k<4 then 1 else 0)
    split <;> omega
  · change F 167=F 164+(1+if k<1 then 1 else 0)
    split <;> omega
  · change F 168=F 164+(1+if k<2 then 1 else 0)
    split <;> omega
  · change F 169=F 164+(1+if k<4 then 1 else 0)
    split <;> omega
  · change F 170=F 164+(2+if k<0 then 1 else 0)
    split <;> omega
  · change F 171=F 164+(2+if k<3 then 1 else 0)
    split <;> omega
  · change F 172=F 164+(2+if k<4 then 1 else 0)
    split <;> omega
  · change F 173=F 164+(3+if k<1 then 1 else 0)
    split <;> omega

theorem six (p : ¬Counter 12 10) : ∃ k : Int, 0≤k ∧ k≤5 ∧ bounded (price k) := by
  obtain ⟨F,h⟩:=dual p
  obtain ⟨k,m,g,e⟩:=form h
  refine ⟨k,m,g,?_⟩
  rintro x y b ⟨n,f⟩
  have q:=h x y b ⟨n,f⟩
  rw [e x f.1,e y f.2.1] at q;omega
end E612.Slate
