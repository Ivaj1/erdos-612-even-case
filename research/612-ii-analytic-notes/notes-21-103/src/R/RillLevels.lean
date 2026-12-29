import RillNeed
namespace E612.Rill
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}
open Ness


def Box.rank (b : Box) := b.l+b.L
def Box.top (b : Box) := b.h+b.H
def Box.first (a b : Box) : Bool :=
  a.rank < b.rank || (a.rank == b.rank && (a.top>b.top ||
    (a.top==b.top && (a.l<b.l || (a.l==b.l && a.h≤b.h)))))
def Box.hull (a b : Box) : Box := ⟨min a.l b.l,max a.h b.h,min a.L b.L,max a.H b.H⟩
def Box.place (ts : List Box) (b : Box) : List Box :=
  match ts with
  | [] => [b]
  | t::ts => if b.rank≤t.top then t.hull b::ts else b::t::ts

def height (k : Int) (t : Claim) := max t.lead (t.loss-k)
def ins (x : Claim) : List Claim → List Claim
  | [] => [x]
  | y::ys => if x.src.first y.src then x::y::ys else y::ins x ys
def add (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x<y then x::y::ys else if x=y then y::ys else y::add x ys
def upper (k base : Int) (xs : List Claim) : List Claim :=
  xs.foldr (fun t l=>if height k t>base then ins t l else l) []
def steps (k : Int) (xs : List Claim) : List Int :=
  xs.foldr (fun t l=>add (height k t) l) []
def pair (k v : Int) (xs : List Claim) :=
  xs.foldl (fun ts t=>if v≤height k t then Box.place ts t.src else ts) []

def levels (k : Int) (xs : List Claim) (base : Int) (h : List Int) : List Tile :=
  match h with
  | [] => []
  | v::vs => (pair k v xs).map (fun b=>⟨b,v-base⟩) ++ levels k xs v vs

def price (A B k : Int) (req : List Claim) : Cover :=
  let base:=if A=B then 0 else -min (raster B) k
  let xs:=upper k base req
  ⟨base,levels k xs base (steps k xs)⟩

def ready (C : Cover) (req : List Claim) (c k A B θ : Int) : Bool :=
  (C.tiles.all (fun t=>0≤t.amt)) && (C.endCost c A Tile.a0≤1000*cap θ) &&
    (C.endCost c B Tile.a1≤1000*cap θ) && (-(raster B)≤C.base) && (0≤C.base+k) &&
    req.all (C.meets k)

theorem readyGuard {C : Cover} {req : List Claim} (h : ready C req x k A B θ=true) :
    Guard C req x k A B θ := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨s,a⟩,b⟩,i⟩,j⟩,l⟩:=h
  exact ⟨⟨fun t e=>of_decide_eq_true (List.all_eq_true.mp s t e),a,b⟩,⟨i,j⟩,l⟩

def check (A B θ : Int) : Bool :=
  let t:=sky A B θ
  t.all (fun i=>i.lead≤11000 && i.loss≤16000) &&
    ready (price A B 5000 t) t 49 5000 A B θ &&
    ready (price A B 2800 t) t 43 2800 A B θ &&
    ready (price A B 0 t) t 25 0 A B θ

theorem sufficient (m : Gap r b A B u v n) (h : check A B θ=true) :
    Nonempty (Sheet r b θ) := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨e,i⟩,j⟩,w⟩:=h
  refine ⟨⟨A,B,u,v,n,sky A B θ,m.toMix,m.top,demand θ m,?_,_,_,_,readyGuard i,readyGuard j,readyGuard w⟩⟩
  intro t a
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp e t a

end E612.Rill
