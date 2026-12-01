import CliqueCoverSubdivision
import UpstreamPolyTime

/-! A polynomial-time edge-list encoder for the exact clique-transversal reduction. -/

namespace CliqueCoverEncoding

open Computability Turing BitstringEncoding ComplexityTheory PolyTimeSqrtH4Proof
open CliqueCoverSubdivision

abbrev Edge := ℕ × ℕ
abbrev Label := ℕ × (ℕ × ℕ)
abbrev OutputEdge := Label × Label

def original (v : ℕ) : Label := (0, v, 0)
def near (e : Edge) : Label := (1, e)
def far (e : Edge) : Label := (2, e)

def segments (e : Edge) : List OutputEdge :=
  [(original e.1, near e), (near e, far e), (far e, original e.2)]

def expand (es : List Edge) : List OutputEdge := es.flatMap segments

def encode (input : List Edge × ℕ) : List OutputEdge × ℕ :=
  (expand input.1, input.2 + input.1.length)

theorem segments_time : IsPolyTime segments := by
  have orig : IsPolyTime original :=
    isPolyTime_pair (isPolyTime_const 0) (isPolyTime_pair isPolyTime_id (isPolyTime_const 0))
  have nl : IsPolyTime near := isPolyTime_pair (isPolyTime_const 1) isPolyTime_id
  have fr : IsPolyTime far := isPolyTime_pair (isPolyTime_const 2) isPolyTime_id
  have first := isPolyTime_comp (isPolyTime_pair (isPolyTime_comp isPolyTime_fst orig) nl)
    isPolyTime_singleton
  have middle := isPolyTime_comp (isPolyTime_pair nl fr) isPolyTime_singleton
  have last := isPolyTime_comp (isPolyTime_pair fr (isPolyTime_comp isPolyTime_snd orig))
    isPolyTime_singleton
  have joined := isPolyTime_comp (isPolyTime_pair middle last) (isPolyTime_append (α := OutputEdge))
  have allThree := isPolyTime_comp (isPolyTime_pair first joined) (isPolyTime_append (α := OutputEdge))
  exact allThree

theorem encode_time : IsPolyTime encode :=
  isPolyTime_pair (isPolyTime_comp isPolyTime_fst (isPolyTime_flatMap segments_time))
    (isPolyTime_comp (isPolyTime_pair isPolyTime_snd
      (isPolyTime_comp isPolyTime_fst isPolyTime_listLength)) isPolyTime_addNat)

theorem expand_length (es : List Edge) : (expand es).length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (segments e ++ expand es).length = 3 * (es.length + 1)
    rw [List.length_append, ih]
    change 3 + 3 * es.length = 3 * (es.length + 1)
    omega

/-- Edges are emitted once. Either orientation witnesses adjacency in their undirected graph. -/
def listed (es : List OutputEdge) (a b : Label) : Prop := (a,b) ∈ es ∨ (b,a) ∈ es

abbrev InputEdge (es : List Edge) := ↥es.toFinset

variable (vertices : Finset ℕ) (es : List Edge)
variable (bounded : ∀ e ∈ es, e.1 ∈ vertices ∧ e.2 ∈ vertices)

def left (e : InputEdge es) : ↥vertices := ⟨e.val.1, (bounded _ (List.mem_toFinset.mp e.property)).1⟩
def right (e : InputEdge es) : ↥vertices := ⟨e.val.2, (bounded _ (List.mem_toFinset.mp e.property)).2⟩

def label : Point (↥vertices) (InputEdge es) → Label
  | .inl v => original v.val
  | .inr (.inl e) => near e.val
  | .inr (.inr e) => far e.val

theorem label_injective : Function.Injective (label vertices es) := by
  rintro (a|a|a) (b|b|b) h <;> simp [label,original,near,far] at h
  all_goals subst b; rfl

private theorem listed_iff (a b : Label) :
    listed (expand es) a b ↔ ∃ e ∈ es,
      ((a,b) = (original e.1, near e) ∨ (a,b) = (near e, far e) ∨
        (a,b) = (far e, original e.2)) ∨
      ((b,a) = (original e.1, near e) ∨ (b,a) = (near e, far e) ∨
        (b,a) = (far e, original e.2)) := by
  simp only [listed, expand, List.mem_flatMap, segments, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (⟨e,he,hab⟩ | ⟨e,he,hba⟩)
    · exact ⟨e,he,Or.inl hab⟩
    · exact ⟨e,he,Or.inr hba⟩
  · rintro ⟨e,he,hab|hba⟩
    · exact Or.inl ⟨e,he,hab⟩
    · exact Or.inr ⟨e,he,hba⟩

/-- The finite graph of the emitted edge list is exactly the graph of the threshold theorem.
The declared vertex set includes isolated input vertices. -/
theorem listed_iff_adj (x y : Point (↥vertices) (InputEdge es)) :
    listed (expand es) (label vertices es x) (label vertices es y) ↔
      (graph (left vertices es bounded) (right vertices es bounded)).Adj x y := by
  rw [listed_iff]
  have edge_mem (e : InputEdge es) : e.val ∈ es := List.mem_toFinset.mp e.property
  have sameRight (e : InputEdge es) (v : ↥vertices) :
      (∃ a, (a,v.val) ∈ es ∧ e.val = (a,v.val)) ↔
        v = right vertices es bounded e := by
    constructor
    · rintro ⟨a,_,h⟩
      exact Subtype.ext (congrArg Prod.snd h).symm
    · intro h
      subst v
      exact ⟨e.val.1,edge_mem e,rfl⟩
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [graph,adjacent,label,left,original,near,far,edge_mem]
  all_goals first
    | exact sameRight _ _
    | exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Read the emitted undirected edge list on the explicitly represented vertices. -/
def decodedGraph : SimpleGraph (Point (↥vertices) (InputEdge es)) where
  Adj x y := listed (expand es) (label vertices es x) (label vertices es y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => (graph (left vertices es bounded)
    (right vertices es bounded)).loopless.irrefl x ((listed_iff_adj vertices es bounded x x).mp h)⟩

theorem encoded_threshold_iff (hn : es.Nodup) (hne : ∀ e ∈ es, e.1 ≠ e.2) (b : ℕ) :
    (decodedGraph vertices es bounded).cliqueTransversalNumber ≤ (encode (es,b)).2 ↔
      ∃ A : Finset (↥vertices),
        (∀ e : InputEdge es, left vertices es bounded e ∈ A ∨ right vertices es bounded e ∈ A) ∧
          A.card ≤ b := by
  have eq : decodedGraph vertices es bounded =
      graph (left vertices es bounded) (right vertices es bounded) :=
    SimpleGraph.ext (funext fun x => funext fun y => propext (listed_iff_adj vertices es bounded x y))
  have card : Fintype.card (InputEdge es) = es.length := by
    change Fintype.card ↥es.toFinset = es.length
    rw [Fintype.card_coe, List.toFinset_card_of_nodup hn]
  have distinct (e : InputEdge es) : left vertices es bounded e ≠ right vertices es bounded e :=
    fun h => hne _ (List.mem_toFinset.mp e.property) (congrArg Subtype.val h)
  rw [eq]
  simpa only [encode,card] using clique_threshold_iff
    (left vertices es bounded) (right vertices es bounded) distinct b

#print axioms encode_time
#print axioms listed_iff_adj
#print axioms encoded_threshold_iff

end CliqueCoverEncoding
