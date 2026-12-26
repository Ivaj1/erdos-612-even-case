import Odd.BeamSheet

/-! Local edge cancellations are composable. The list passed to the last
sort consists only of exposed edges and the exterior fan. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam
set_option maxHeartbeats 2400000
abbrev Cell := ℕ × ℕ
def Boundary (ns : List Cell) (es : List Edge) :=
  ∀ g, Alt g → (((ns.map Prod.fst).map face).map (triSum g)).sum = (es.map (eval g)).sum

structure Checked (s : Spec) (ns : List Cell) (es : List Edge) : Prop where
  localTest : ns.all (fun v => check s v.1 v.2) = true
  exposed : Boundary ns es

variable {s : Spec} {ns ms : List Cell} {es ds : List Edge} {p : Patch}

theorem piece (hg : ns.all (fun v => check s v.1 v.2)=true)
    (h : closed (ns.map Prod.fst) es=true) : Checked s ns es :=
  ⟨hg, fun _ ha => cancellation h ha⟩

theorem join (i : Checked s ns es) (j : Checked s ms ds) :
    Checked s (ns++ms) (es++ds) := by
  refine ⟨by rw [List.all_append,i.localTest,j.localTest];rfl,?_⟩
  intro g h
  simp only [List.map_append,List.sum_append,i.exposed g h,j.exposed g h]

def fold (es : List Edge) (p : Patch) :=
  let all := es ++ p.extra.flatMap edges ++ (p.roof::p.sides).map Prod.swap
  ordering 14 all.length all == ordering 14 all.length (all.map Prod.swap)
def sealedOK (s : Spec) (es : List Edge) (p : Patch) :=
  top p.roof && p.sides.all wall && p.extra.all (pad s.cfg) && fold es p

theorem close (k : Boundary ns es) (h : fold es p = true)
    (g : V → V → ℚ) (hg : Alt g) :
    ((((ns.map Prod.fst)++p.extra).map face).map (triSum g)).sum =
      ((p.roof::p.sides).map (eval g)).sum := by
  let all := es ++ p.extra.flatMap edges ++ (p.roof::p.sides).map Prod.swap
  have eq : ordering 14 all.length all = ordering 14 all.length (all.map Prod.swap) :=
    beq_iff_eq.mp h
  have perm : List.Perm all (all.map Prod.swap) :=
    (ordering_perm 14 all.length all).symm.trans (eq ▸ ordering_perm 14 all.length (all.map Prod.swap))
  have a := (perm.map (eval g)).sum_eq
  rw [revsum hg] at a
  unfold all at a
  rw [List.map_append,List.sum_append,List.map_append,List.sum_append,revsum hg,facelist] at a
  rw [List.map_append,List.map_append,List.sum_append,k g hg]
  linarith

theorem assemble (hs : Fit s) (hg : Checked s ns es)
    (ha : sealedOK s es p=true) : Surface s (((ns.map Prod.fst)++p.extra).map face) := by
  simp only [sealedOK,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨roof,sides⟩,extra⟩,e⟩ := ha
  have approve : ∀ f∈((ns.map Prod.fst)++p.extra).map face, Approved s.cfg f ∧ Strong s f := by
    intro f hf
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hn with hn|hn
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
      exact cell hs (List.all_eq_true.mp hg.localTest x hx)
    have h := List.all_eq_true.mp extra _ hn
    exact ⟨certify_pad h,pad_zero h⟩
  exact ⟨⟨hs.top,⟨fun f hf => (approve f hf).1.pos,
    ⟨_,_,roof,sides,close hg.exposed e⟩⟩,fun f hf => (approve f hf).1⟩,
    fun f hf => (approve f hf).2⟩
end E612.Odd.Cross.Strip.Mesh.Beam
