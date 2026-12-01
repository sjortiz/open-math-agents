import FormalConjectures.Wikipedia.PetersenColoringConjecture
import Mathlib
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Check the two-edge deletion certificate for the published 52-vertex graph.

The definitions and Petersen-coloring disproof below come from the accepted LeftToSolve proof by
@AkiRA-COM-FP, git blob 2329432e2442e08401f9893f15c080408ed77122, under Apache License 2.0.
https://lefttosolve.com/p/PetersenColoringConjecture.petersen_coloring_conjecture
The three-edge-coloring implication, matching cover, and two-edge deletion certificate are the
subsequent balanced clustering research. The final declarations are in namespace G52EdgeDeletion. -/

/-
# A 52-vertex counterexample to the Petersen coloring conjecture

Constructs the 52-vertex cubic bridgeless counterexample of Goedgebeur et al.
(arXiv:2608.10028) from three 17-vertex 5-poles `F` (each built from two 8-vertex
Petersen 4-poles `W`) around a central vertex. Defining `G52` directly from its
edge list eliminates the redundant adjacency table and equivalence proofs.
-/

namespace OMA.PetersenDisproof

open SimpleGraph

abbrev V := Fin 52
abbrev C := Fin 15
abbrev Star := C × C × C
abbrev CP := C × C

def starAt : Fin 10 → Star :=
  ![(0, 4, 10), (0, 1, 11), (1, 2, 12), (2, 3, 13), (3, 4, 14),
    (5, 9, 10), (7, 8, 11), (5, 6, 12), (8, 9, 13), (6, 7, 14)]

def perms (s : Star) : List Star :=
  let (a, b, c) := s
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

def stars : List Star := (List.ofFn starAt).flatMap perms

def after : C → List CP :=
  ![[(4, 10), (10, 4), (1, 11), (11, 1)], [(0, 11), (11, 0), (2, 12), (12, 2)], [(1, 12), (12, 1), (3, 13), (13, 3)],
    [(2, 13), (13, 2), (4, 14), (14, 4)], [(0, 10), (10, 0), (3, 14), (14, 3)], [(9, 10), (10, 9), (6, 12), (12, 6)],
    [(5, 12), (12, 5), (7, 14), (14, 7)], [(8, 11), (11, 8), (6, 14), (14, 6)], [(7, 11), (11, 7), (9, 13), (13, 9)],
    [(5, 10), (10, 5), (8, 13), (13, 8)], [(0, 4), (4, 0), (5, 9), (9, 5)], [(0, 1), (1, 0), (7, 8), (8, 7)],
    [(1, 2), (2, 1), (5, 6), (6, 5)], [(2, 3), (3, 2), (8, 9), (9, 8)], [(3, 4), (4, 3), (6, 7), (7, 6)]]

lemma after_ok : stars.all (fun (a, b, c) => (after a).contains (b, c)) = true := by decide +kernel

def between (a b : C) : List C := (after a).filterMap fun (y, z) => if y == b then some z else none

lemma after_mem {a b c : C} (h : (a, b, c) ∈ stars) : (b, c) ∈ after a :=
  List.contains_iff_mem.1 (List.all_eq_true.1 after_ok _ h)

lemma between_mem {a b c : C} (h : (a, b, c) ∈ stars) : c ∈ between a b :=
  List.mem_filterMap.2 ⟨(b, c), after_mem h, by simp⟩

structure WPins where
  i₁ : C
  o₁ : C
  i₂ : C
  o₂ : C
  deriving BEq, ReflBEq, LawfulBEq

def wRows : List WPins :=
  stars.flatMap fun (a, b, c) => (after b).flatMap fun (d, e) =>
  (after a).flatMap fun (f, i₁) => (after e).flatMap fun (h, o₂) =>
  (between f h).flatMap fun j => (after d).flatMap fun (k, o₁) =>
  (between j k).flatMap fun l => (between c l).map fun i₂ => ⟨i₁, o₁, i₂, o₂⟩

lemma w_mem {a b c d e f h j k l i₁ o₁ i₂ o₂ : C}
    (v1 : (a, b, c) ∈ stars) (v2 : (b, d, e) ∈ stars) (v0 : (a, f, i₁) ∈ stars) (v6 : (e, h, o₂) ∈ stars)
    (v4 : (f, h, j) ∈ stars) (v3 : (d, k, o₁) ∈ stars) (v7 : (j, k, l) ∈ stars) (v5 : (c, l, i₂) ∈ stars) :
    ⟨i₁, o₁, i₂, o₂⟩ ∈ wRows :=
  List.mem_flatMap.2 ⟨(a, b, c), v1, List.mem_flatMap.2 ⟨(d, e), after_mem v2,
  List.mem_flatMap.2 ⟨(f, i₁), after_mem v0, List.mem_flatMap.2 ⟨(h, o₂), after_mem v6,
  List.mem_flatMap.2 ⟨j, between_mem v4, List.mem_flatMap.2 ⟨(k, o₁), after_mem v3,
  List.mem_flatMap.2 ⟨l, between_mem v7, List.mem_map.2 ⟨i₂, between_mem v5, rfl⟩⟩⟩⟩⟩⟩⟩⟩

def wBoundary (i : C) : List WPins :=
  let opp := (after i).flatMap fun (o, x) => (after x).filterMap fun (b, c) =>
    if b != i && c != i then some ⟨i, o, b, c⟩ else none
  (([i] ++ (after i).map Prod.fst ++ opp.map WPins.i₂).map fun b => ⟨i, i, b, b⟩) ++ opp

set_option maxRecDepth 10000 in
lemma wBoundary_ok : wRows.all (fun p => (wBoundary p.i₁).contains p) = true := by decide +kernel

structure FRow where
  red : CP
  blue : CP
  green : C

def fRows : List FRow :=
  (List.ofFn wBoundary).flatMap fun tops => tops.flatMap fun top =>
    (wBoundary top.o₂).flatMap fun bot => (between top.o₁ bot.i₂).map fun g =>
      ⟨(top.i₁, bot.o₂), (top.i₂, bot.o₁), g⟩

lemma f_mem {r₁ r₂ b₁ b₂ g left top bot : C}
    (ht : ⟨r₁, top, b₁, left⟩ ∈ wRows) (hb : ⟨left, b₂, bot, r₂⟩ ∈ wRows) (hg : (top, bot, g) ∈ stars) :
    ⟨(r₁, r₂), (b₁, b₂), g⟩ ∈ fRows :=
  List.mem_flatMap.2 ⟨wBoundary r₁, List.mem_ofFn.2 ⟨r₁, rfl⟩,
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 wBoundary_ok _ ht),
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 wBoundary_ok _ hb),
    List.mem_map.2 ⟨g, between_mem hg, rfl⟩⟩⟩⟩

def pIdx (p : CP) : Nat := 15 * p.1.1 + p.2.1
def eIdx (a b : CP) : Nat := 225 * pIdx a + pIdx b

def pairMat (src dst : FRow → CP) : List FRow → Nat
  | [] => 0
  | r :: rs => (1 <<< eIdx (src r) (dst r)) ||| pairMat src dst rs

def pairRow (m : Nat) (p : CP) : Nat := (m >>> (225 * pIdx p)) % 2 ^ 225

lemma row_bit (src dst : FRow → CP) {rows : List FRow} {r : FRow} (hr : r ∈ rows) :
    (pairRow (pairMat src dst rows) (src r)).testBit (pIdx (dst r)) = true := by
  have hlt : pIdx (dst r) < 225 := by unfold pIdx; omega
  simp only [pairRow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hlt, Bool.true_and]
  induction rows with
  | nil => simp at hr
  | cons _ _ ih =>
    rcases List.mem_cons.1 hr with rfl | h
    · simp [pairMat, eIdx, Nat.shiftLeft_eq]
    · simp [pairMat, ih h]

def clash (o i : Nat) (r : FRow) : Nat := pairRow o r.blue &&& pairRow i r.red

def triFree : Bool :=
  let o := pairMat FRow.red FRow.blue fRows
  let i := pairMat FRow.blue FRow.red fRows
  fRows.all fun r => clash o i r == 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma triFree_ok : triFree = true := by decide +kernel

lemma no_ring {a b c : CP} {g₁ g₂ g₃ : C}
    (h₁ : ⟨a, b, g₁⟩ ∈ fRows) (h₂ : ⟨b, c, g₂⟩ ∈ fRows) (h₃ : ⟨c, a, g₃⟩ ∈ fRows) : False := by
  let out := pairMat FRow.red FRow.blue fRows
  let inn := pairMat FRow.blue FRow.red fRows
  have test : fRows.all (fun r => clash out inn r == 0) = true := triFree_ok
  have hz : clash out inn ⟨a, b, g₁⟩ = 0 := beq_iff_eq.1 (List.all_eq_true.1 test _ h₁)
  have hb : (pairRow out b).testBit (pIdx c) = true := row_bit FRow.red FRow.blue (rows := fRows) (r := ⟨b, c, g₂⟩) h₂
  have ha : (pairRow inn a).testBit (pIdx c) = true := row_bit FRow.blue FRow.red (rows := fRows) (r := ⟨c, a, g₃⟩) h₃
  have hf := congrArg (fun n : Nat => n.testBit (pIdx c)) hz
  change (pairRow out b &&& pairRow inn a).testBit (pIdx c) = _ at hf
  rw [Nat.testBit_and, hb, ha] at hf; simp at hf

def wEdges : List (V × V) := [(0, 1), (1, 2), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (4, 7)]
def shE (n : V) (es : List (V × V)) := es.map fun (a, b) => (a + n, b + n)
def fEdges : List (V × V) := wEdges ++ shE 8 wEdges ++ [(6, 8), (3, 16), (13, 16)]
def graphEdges : List (V × V) :=
  fEdges ++ shE 17 fEdges ++ shE 34 fEdges ++
    [(16, 51), (33, 51), (50, 51), (5, 17), (11, 31), (22, 34), (28, 48), (39, 0), (45, 14)]

def nbrs (u : V) : List V :=
  graphEdges.filterMap fun (a, b) => if a == u then some b else if b == u then some a else none

lemma mem_nbrs (u v : V) : v ∈ nbrs u ↔ (u, v) ∈ graphEdges ∨ (v, u) ∈ graphEdges := by
  simp only [nbrs, List.mem_filterMap, Prod.exists, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, h⟩
    split_ifs at h with h1 h2
    · exact Or.inl (h1 ▸ Option.some.inj h ▸ hab)
    · exact Or.inr (h2 ▸ Option.some.inj h ▸ hab)
  · rintro (h | h)
    · exact ⟨u, v, h, by simp⟩
    · by_cases huv : v = u
      · exact ⟨u, v, huv ▸ h, by simp [huv]⟩
      · exact ⟨v, u, h, by simp [huv]⟩

lemma no_loops : ∀ u : V, (u, u) ∉ graphEdges := by decide +kernel

def G52 : SimpleGraph V where
  Adj u v := (u, v) ∈ graphEdges ∨ (v, u) ∈ graphEdges
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => no_loops u (h.elim id id)⟩

instance : DecidableRel G52.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 10000 in
lemma nbrs_card : ∀ u : V, (nbrs u).toFinset.card = 3 := by decide +kernel

lemma cubic (u : V) : G52.degree u = 3 := by
  have h : G52.neighborFinset u = (nbrs u).toFinset := by
    ext v; rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset, mem_nbrs]; rfl
  exact (congrArg Finset.card h).trans (nbrs_card u)

abbrev Detour := V × V × List V

def wDet : List Detour := [
  (0, 1, [4, 6, 2]), (1, 2, [0, 4, 6]), (2, 3, [1, 5, 7]), (0, 4, [1, 2, 6]), (1, 5, [0, 4, 7]),
  (2, 6, [1, 0, 4]), (3, 7, [2, 1, 5]), (4, 6, [0, 1, 2]), (5, 7, [1, 0, 4]), (4, 7, [0, 1, 5])]

def shD (n : V) (ps : List Detour) : List Detour := ps.map fun (u, v, xs) => (u + n, v + n, xs.map (· + n))

def fDet : List Detour :=
  wDet ++ shD 8 wDet ++ [(6, 8, [2, 3, 16, 13, 9]), (3, 16, [2, 6, 8, 9, 13]), (13, 16, [9, 8, 6, 2, 3])]

def detours : List Detour :=
  fDet ++ shD 17 fDet ++ shD 34 fDet ++ [
    (16, 51, [3, 2, 1, 0, 39, 41, 37, 50]), (33, 51, [20, 19, 18, 17, 5, 7, 3, 16]),
    (50, 51, [37, 36, 35, 34, 22, 24, 20, 33]), (5, 17, [1, 0, 39, 35, 34, 22, 18]),
    (11, 31, [10, 14, 45, 44, 48, 28, 27]), (22, 34, [18, 17, 5, 1, 0, 39, 35]),
    (28, 48, [27, 31, 11, 10, 14, 45, 44]), (39, 0, [35, 34, 22, 18, 17, 5, 1]),
    (45, 14, [44, 48, 28, 27, 31, 11, 10])]

def pathOk (e : Sym2 V) (u v : V) : List V → Bool
  | [] => decide ((G52.deleteEdges {e}).Adj u v)
  | x :: xs => decide ((G52.deleteEdges {e}).Adj u x) && pathOk e x v xs

lemma reaches_path {e : Sym2 V} {u v : V} (xs : List V) (h : pathOk e u v xs = true) :
    (G52.deleteEdges {e}).Reachable u v := by
  induction xs generalizing u with
  | nil => exact ⟨.cons (of_decide_eq_true h) .nil⟩
  | cons x xs ih =>
    simp only [pathOk, Bool.and_eq_true] at h
    obtain ⟨p⟩ := ih h.2
    exact ⟨.cons (of_decide_eq_true h.1) p⟩

lemma det_cov : detours.map (fun d => (d.1, d.2.1)) = graphEdges := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma det_ok : detours.all (fun d => pathOk s(d.1, d.2.1) d.1 d.2.1 d.2.2) = true := by decide +kernel

lemma bridgeless : G52.IsBridgeless := by
  intro edge; induction edge using Sym2.inductionOn with | _ u v =>
    have fwd {a b : V} (h : (a, b) ∈ graphEdges) : ¬ G52.IsBridge s(a, b) := by
      obtain ⟨⟨a', b', xs⟩, hm, hab⟩ := List.mem_map.1 (det_cov.symm ▸ h)
      change (a', b') = (a, b) at hab; cases hab
      exact fun hb => isBridge_iff.1 hb (reaches_path xs (List.all_eq_true.1 det_ok _ hm))
    intro he
    rcases G52.mem_edgeSet.1 he with h | h
    · exact fwd h
    · rw [Sym2.eq_swap]; exact fwd h

def pVertex : Fin 10 → PetersenVertex :=
  ![⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩,
    ⟨{2, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩]

def edgeEnds : C → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6),
    (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

def pEdge (c : C) : Sym2 PetersenVertex := s(pVertex (edgeEnds c).1, pVertex (edgeEnds c).2)

lemma pV_surj : ∀ w : PetersenVertex, ∃ i, pVertex i = w := by decide +kernel
lemma pE_inj : Function.Injective pEdge := by change ∀ a b : C, pEdge a = pEdge b → a = b; decide +kernel
def starCols (s : Star) : List C := [s.1, s.2.1, s.2.2]
lemma p_inc : ∀ i : Fin 10, petersenGraph.incidenceFinset (pVertex i) = (starCols (starAt i)).toFinset.image pEdge := by
  decide +kernel

abbrev Col := Sym2 V → Sym2 PetersenVertex
noncomputable def paint (φ : Col) (u v : V) : C := Function.invFun pEdge (φ s(u, v))
lemma paint_comm (φ : Col) (u v : V) : paint φ u v = paint φ v u := congrArg (fun e => Function.invFun pEdge (φ e)) Sym2.eq_swap

def VN (v a b c : V) : Prop := G52.Adj v a ∧ G52.Adj v b ∧ G52.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
instance (v a b c : V) : Decidable (VN v a b c) := by unfold VN; infer_instance

lemma v_star {φ : Col} (hφ : PetersenColoringConjecture.IsPetersenColoring G52 φ)
    {v a b c : V} (h : VN v a b c) : (paint φ v a, paint φ v b, paint φ v c) ∈ stars := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  obtain ⟨w, hw, hInj⟩ := hφ v; obtain ⟨i, rfl⟩ := pV_surj w
  have inc (x : V) (hx : G52.Adj v x) : s(v, x) ∈ G52.incidenceFinset v :=
    (G52.mem_incidenceFinset v _).2 ((G52.mem_incidenceSet v x).2 hx)
  have code (x : V) (hx : G52.Adj v x) : paint φ v x ∈ starCols (starAt i) ∧ pEdge (paint φ v x) = φ s(v, x) := by
    have he : φ s(v, x) ∈ (G52.incidenceFinset v).image φ := Finset.mem_image.2 ⟨_, inc x hx, rfl⟩
    rw [hw, p_inc i] at he
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.1 he
    have hp : paint φ v x = d := by unfold paint; rw [← heq]; exact Function.leftInverse_invFun pE_inj d
    exact ⟨hp ▸ List.mem_toFinset.1 hd, hp ▸ heq⟩
  have diff {x y : V} (hx : G52.Adj v x) (hy : G52.Adj v y) (hne : x ≠ y) : paint φ v x ≠ paint φ v y := fun heq => by
    have hs := hInj (inc x hx) (inc y hy) ((code x hx).2.symm.trans ((congrArg pEdge heq).trans (code y hy).2))
    exact hne (Sym2.congr_left.1 (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap)))
  refine List.mem_flatMap.2 ⟨starAt i, List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  rcases hst : starAt i with ⟨x, y, z⟩
  have h1 := (code a ha).1; have h2 := (code b hb).1; have h3 := (code c hc).1
  rw [hst] at h1 h2 h3
  have d1 := diff ha hb hab; have d2 := diff ha hc hac; have d3 := diff hb hc hbc
  simp only [starCols, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> simp_all [perms]

def WN (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Prop :=
  VN (p 1) (p 0) (p 2) (p 5) ∧ VN (p 2) (p 1) (p 3) (p 6) ∧ VN (p 0) (p 1) (p 4) i₁ ∧
  VN (p 6) (p 2) (p 4) o₂ ∧ VN (p 4) (p 0) (p 6) (p 7) ∧ VN (p 3) (p 2) (p 7) o₁ ∧
  VN (p 7) (p 4) (p 3) (p 5) ∧ VN (p 5) (p 1) (p 7) i₂
instance (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Decidable (WN p i₁ o₁ i₂ o₂) := by unfold WN; infer_instance

lemma col_w {φ : Col} (hφ : PetersenColoringConjecture.IsPetersenColoring G52 φ)
    {p : Fin 8 → V} {i₁ o₁ i₂ o₂ : V} (h : WN p i₁ o₁ i₂ o₂) :
    ⟨paint φ (p 0) i₁, paint φ (p 3) o₁, paint φ (p 5) i₂, paint φ (p 6) o₂⟩ ∈ wRows := by
  obtain ⟨h1, h2, h0, h6, h4, h3, h7, h5⟩ := h
  exact w_mem (v_star hφ h1) (by simpa only [paint_comm φ (p 2) (p 1)] using v_star hφ h2)
    (by simpa only [paint_comm φ (p 0) (p 1)] using v_star hφ h0)
    (by simpa only [paint_comm φ (p 6) (p 2)] using v_star hφ h6)
    (by simpa only [paint_comm φ (p 4) (p 0), paint_comm φ (p 4) (p 6)] using v_star hφ h4)
    (by simpa only [paint_comm φ (p 3) (p 2)] using v_star hφ h3)
    (by simpa only [paint_comm φ (p 7) (p 4), paint_comm φ (p 7) (p 3)] using v_star hφ h7)
    (by simpa only [paint_comm φ (p 5) (p 1), paint_comm φ (p 5) (p 7)] using v_star hφ h5)

def up (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + i.1, by omega⟩
def lo (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + 8 + i.1, by omega⟩
def junc (k : Fin 3) : V := ⟨17 * k.1 + 16, by omega⟩

set_option maxRecDepth 20000 in
lemma up_n : ∀ k : Fin 3, WN (up k) (up (k + 2) 5) (junc k) (up (k + 1) 0) (lo k 0) := by decide +kernel
set_option maxRecDepth 20000 in
lemma lo_n : ∀ k : Fin 3, WN (lo k) (up k 6) (lo (k + 1) 6) (junc k) (lo (k + 2) 3) := by decide +kernel
lemma ju_n : ∀ k : Fin 3, VN (junc k) (up k 3) (lo k 5) 51 := by decide +kernel

end OMA.PetersenDisproof

open OMA.PetersenDisproof in
theorem OMA.disproof : ¬ (type_of% @PetersenColoringConjecture.petersen_coloring_conjecture) := by
  intro h; obtain ⟨φ, hφ⟩ := h G52 cubic bridgeless
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5), paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (junc k) 51⟩ ∈ fRows := by
    have ht := col_w hφ (up_n k); have hb := col_w hφ (lo_n k); have hg := v_star hφ (ju_n k)
    rw [paint_comm φ (lo k 0) (up k 6)] at hb
    rw [paint_comm φ (junc k) (up k 3), paint_comm φ (junc k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      paint_comm φ (up k 5) (up (k + 1) 0), paint_comm φ (lo k 3) (lo (k + 1) 6)] using f_mem ht hb hg
  exact no_ring (cf 0) (cf 1) (cf 2)

/- A proper three-edge coloring of a cubic graph gives a Petersen coloring. -/

namespace ThreeColorsToPetersen

open SimpleGraph Finset PetersenColoringConjecture

private def PetersenVertex01 : PetersenVertex := ⟨{0, 1}, by decide⟩

private def starEdge (i : Fin 3) : Sym2 PetersenVertex :=
  s(PetersenVertex01, (![⟨{2, 3}, by decide⟩, ⟨{2, 4}, by decide⟩,
    ⟨{3, 4}, by decide⟩] : Fin 3 → PetersenVertex) i)

private theorem starEdge_injective : Function.Injective starEdge := by
  change ∀ i j : Fin 3, starEdge i = starEdge j → i = j
  decide +kernel

private theorem starEdge_image :
    (Finset.univ : Finset (Fin 3)).image starEdge =
      petersenGraph.incidenceFinset PetersenVertex01 := by
  decide +kernel

/-- A proper three-edge coloring of a finite cubic graph maps every vertex
star bijectively to the fixed star at the Petersen vertex `{0,1}`. -/
theorem exists_petersen_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : ∀ v, G.degree v = 3)
    (hcolor : G.lineGraph.Colorable 3) :
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ := by
  classical
  obtain ⟨coloring⟩ := hcolor
  let color (e : Sym2 V) : Fin 3 := if h : e ∈ G.edgeSet then coloring ⟨e, h⟩ else 0
  refine ⟨starEdge ∘ color, fun v => ?_⟩
  have inj : Set.InjOn color (G.incidenceFinset v : Set (Sym2 V)) := by
    intro e he f hf hcolors
    rw [Finset.mem_coe, incidenceFinset_eq_filter, Finset.mem_filter,
      mem_edgeFinset] at he hf
    by_contra hne
    exact coloring.valid (lineGraph_adj_iff_exists.mpr
      ⟨fun h => hne (congrArg Subtype.val h), v, he.2, hf.2⟩)
      (by simpa [color, he.1, hf.1] using hcolors)
  refine ⟨PetersenVertex01, ?_, ?_⟩
  · have himage : (G.incidenceFinset v).image color = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn inj, card_incidenceFinset_eq_degree, hcubic v]
      rfl
    rw [← Finset.image_image, himage, starEdge_image]
  · exact starEdge_injective.injOn.comp inj (fun _ _ => Set.mem_univ _)

end ThreeColorsToPetersen

/- # A six-perfect-matching double cover on the published 52-vertex graph

`PublishedPetersen` is the unchanged source from LeftToSolve proof #5994,
credited to @AkiRA-COM-FP. The verifier loads that source under a stable local
module name. The graph and its adjacency relation are imported directly.

Goedgebeur et al., §5.5, report existence for both of their 52-vertex graphs.
Here the certificate is six partner tables for the exact graph in the public
refutation. The target predicate is the one used by the open Berge–Fulkerson
branch R1.H2. The theorem below concerns this graph.

* https://lefttosolve.com/p/PetersenColoringConjecture.petersen_coloring_conjecture
* https://lefttosolve.com/p/BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2
* https://arxiv.org/html/2608.10028v4#S5.SS5
-/

namespace LeftToSolveG52
open SimpleGraph OMA.PetersenDisproof BergeFulkersonConjecture

/-- Entry (i,v) is the neighbor paired to v in the i-th perfect matching. -/
def mate : Fin 6 → V → V := ![
    ![4, 2, 1, 7, 0, 17, 8, 3, 6, 13, 11, 10, 15,
      9, 45, 12, 51, 5, 19, 18, 33, 23, 24, 21, 22, 29,
      30, 31, 32, 25, 26, 27, 28, 20, 38, 39, 40, 41, 34,
      35, 36, 37, 43, 42, 48, 14, 49, 50, 44, 46, 47, 16],
    ![4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8,
      9, 10, 11, 51, 21, 19, 18, 24, 17, 34, 25, 20, 23,
      27, 26, 32, 31, 33, 29, 28, 30, 22, 39, 37, 36, 41,
      35, 42, 38, 40, 44, 43, 49, 48, 50, 46, 45, 47, 16],
    ![39, 2, 1, 16, 6, 7, 4, 5, 9, 8, 11, 10, 14,
      15, 12, 13, 3, 18, 17, 20, 19, 23, 24, 21, 22, 26,
      25, 28, 27, 31, 32, 29, 30, 51, 35, 34, 40, 50, 41,
      0, 36, 38, 46, 47, 48, 49, 42, 43, 44, 45, 37, 33],
    ![1, 0, 3, 2, 7, 17, 8, 4, 6, 10, 9, 15, 14,
      16, 12, 11, 13, 5, 22, 20, 19, 24, 18, 25, 21, 23,
      30, 31, 48, 32, 26, 27, 29, 51, 38, 36, 35, 50, 34,
      41, 42, 39, 40, 47, 45, 44, 49, 43, 28, 46, 37, 33],
    ![1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 14, 31, 15,
      16, 10, 12, 13, 21, 22, 23, 24, 17, 18, 19, 20, 26,
      25, 28, 27, 32, 33, 11, 29, 30, 35, 34, 37, 36, 40,
      41, 38, 39, 43, 42, 45, 44, 48, 49, 46, 47, 51, 50],
    ![39, 5, 6, 16, 7, 1, 2, 4, 12, 10, 9, 31, 8,
      15, 45, 13, 3, 18, 17, 23, 33, 24, 34, 19, 21, 29,
      27, 26, 48, 25, 32, 11, 30, 20, 22, 36, 35, 41, 40,
      0, 38, 37, 46, 44, 43, 14, 42, 49, 28, 47, 51, 50]]

private theorem partner_edge : ∀ i v, G52.Adj v (mate i v) := by decide +kernel

private theorem partner_invol : ∀ i v, mate i (mate i v) = v := by decide +kernel

def matching (i : Fin 6) : G52.Subgraph where
  verts := Set.univ
  Adj u v := mate i u = v
  adj_sub := fun {u _v} h => h ▸ partner_edge i u
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun u _v h => h ▸ partner_invol i u⟩

theorem perfect (i : Fin 6) : (matching i).IsPerfectMatching :=
  ⟨fun v _ => ⟨mate i v, rfl, fun _ hy => Eq.symm hy⟩, fun v => Set.mem_univ v⟩

private def hasTwo (u v : V) : Bool :=
  decide ((Finset.univ.filter (fun i : Fin 6 => mate i u = v)).card = 2)

set_option maxRecDepth 20000 in
private theorem neighbors_covered : ∀ u : V, (nbrs u).all (hasTwo u) = true := by
  decide +kernel

theorem six_double_cover : IsPerfectMatchingCover G52 6 2 matching := by
  classical
  refine ⟨perfect, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hmem : v ∈ nbrs u := (mem_nbrs u v).mpr (G52.mem_edgeSet.mp he)
    have h := of_decide_eq_true (List.all_eq_true.mp (neighbors_covered u) v hmem)
    convert h using 1
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
    rfl

/-- Specialize the last step of @AkiRA-COM-FP's refutation to the witness graph,
using that contributor's local compatibility and ring lemmas verbatim. -/
theorem no_petersen_coloring : ¬ ∃ φ, PetersenColoringConjecture.IsPetersenColoring G52 φ := by
  rintro ⟨φ, hφ⟩
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5),
    paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (junc k) 51⟩ ∈ fRows := by
    have ht := col_w hφ (up_n k)
    have hb := col_w hφ (lo_n k)
    have hg := v_star hφ (ju_n k)
    rw [paint_comm φ (lo k 0) (up k 6)] at hb
    rw [paint_comm φ (junc k) (up k 3), paint_comm φ (junc k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      paint_comm φ (up k 5) (up (k + 1) 0),
      paint_comm φ (lo k 3) (lo (k + 1) 6)] using f_mem ht hb hg
  exact no_ring (cf 0) (cf 1) (cf 2)

#print axioms six_double_cover
#print axioms no_petersen_coloring

end LeftToSolveG52

/- A finite two-edge deletion certificate for the published G52 graph.

The lower bound of two follows mathematically from parity. If deletion of
one edge allowed a proper three-edge coloring, any color would be missing
at an even number of vertices because its edges form a matching on an even
number of vertices. Only the two endpoints can miss a color, and each
misses exactly one. They must miss the same color, allowing the edge to be
restored. The Lean results here check the finite upper bound and the
published non-colorability before deletion.
-/

namespace G52EdgeDeletion

open SimpleGraph OMA.PetersenDisproof

/-- The edges left uncolored by extraction from the optimal clustering partition. -/
def deleted : Finset (Sym2 V) := {s(5, 7), s(17, 21)}

def remainder : SimpleGraph V := G52.deleteEdges (deleted : Set (Sym2 V))

/-- Extracted colors in the exact order of the published `graphEdges`. -/
def labels : List (Option (Fin 3)) :=
  [some 0, some 1, some 2, some 2, some 2, some 0, some 1, some 1, none, some 0, some 1, some 2, some 1, some 0, some 0, some 0, some 0, some 2, some 2, some 1,
   some 2, some 0, some 1, some 2, some 0, some 2, none, some 1, some 1, some 0, some 0, some 2, some 1, some 0, some 2, some 0, some 1, some 1, some 1, some 1,
   some 0, some 0, some 2, some 2, some 1, some 2, some 2, some 1, some 2, some 1, some 0, some 0, some 1, some 2, some 2, some 0, some 2, some 1, some 2, some 0,
   some 0, some 0, some 0, some 1, some 1, some 2, some 1, some 0, some 2, some 2, some 0, some 1, some 0, some 2, some 0, some 2, some 1, some 1]

private def indexed := graphEdges.zip labels

/-- Look up the extracted color of an unordered edge. -/
def label (e : Sym2 V) : Option (Fin 3) :=
  ((indexed.find? fun ((a, b), _) => s(a,b) == e).map Prod.snd).join

theorem labels_length : labels.length = graphEdges.length := by decide +kernel

theorem deleted_count : deleted.card = 2 := by decide +kernel

theorem deleted_are_edges : ∀ e ∈ deleted, e ∈ G52.edgeSet := by decide +kernel

theorem gap_check : ∀ u v : V, v ∈ nbrs u →
    (label s(u,v)).isNone = decide (s(u,v) ∈ deleted) := by
  decide +kernel

private def remainingNeighbors (u : V) : List V :=
  (nbrs u).filter fun v => !(decide (s(u,v) ∈ deleted))

private theorem distinct_colors :
    ∀ u, ((remainingNeighbors u).map fun v => (label s(u,v)).getD 0).Nodup := by
  decide +kernel

private theorem mem_remainingNeighbors {u v : V} :
    v ∈ remainingNeighbors u ↔ remainder.Adj u v := by
  simp [remainingNeighbors, remainder, mem_nbrs, G52]

/-- The extracted labels give a proper coloring of the exact graph with
the two specified edges removed. -/
theorem remainder_colorable : remainder.lineGraph.Colorable 3 := by
  refine ⟨⟨fun e => (label e.val).getD 0, ?_⟩⟩
  intro e f adjacent same
  obtain ⟨different, u, heu, hfu⟩ := lineGraph_adj_iff_exists.mp adjacent
  obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp heu
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hfu
  have hav : remainder.Adj u v := by simpa [hv] using e.property
  have haw : remainder.Adj u w := by simpa [hw] using f.property
  have h : v = w := List.inj_on_of_nodup_map (distinct_colors u)
    (mem_remainingNeighbors.mpr hav) (mem_remainingNeighbors.mpr haw)
    (by simpa [hv, hw] using same)
  exact different (Subtype.ext (by rw [hv, hw, h]))

theorem published_graph_not_colorable : ¬ G52.lineGraph.Colorable 3 :=
  fun colored => LeftToSolveG52.no_petersen_coloring
    (ThreeColorsToPetersen.exists_petersen_coloring G52 cubic colored)

/-- At a fixed vertex, the colors seen on its incident edges are distinct. -/
private theorem local_color_injective {α : Type} (G : SimpleGraph α)
    (color : G.lineGraph.Coloring (Fin 3)) (u v w : α)
    (hv : G.Adj u v) (hw : G.Adj u w)
    (same : color ⟨s(u,v), hv⟩ = color ⟨s(u,w), hw⟩) : v = w := by
  by_contra hne
  apply color.valid (lineGraph_adj_iff_exists.mpr ⟨?_, u,
    Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩) same
  intro eq
  have hp := congrArg Subtype.val eq
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨_, h⟩ | ⟨rfl, rfl⟩
  · exact hne h
  · exact hne rfl

/-- A proper three-edge coloring of a finite even-order cubic graph
after deleting one edge extends to the original graph. -/
theorem colorable_of_delete_single {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hcubic : ∀ v, G.degree v = 3)
    (heven : Even (Fintype.card α)) (a b : α) (hab : G.Adj a b)
    (hc : (G.deleteEdges {s(a,b)}).lineGraph.Colorable 3) :
    G.lineGraph.Colorable 3 := by
  classical
  let H := G.deleteEdges {s(a,b)}
  obtain ⟨color⟩ := hc
  let paint (v w : α) : Fin 3 := if hv : H.Adj v w then color ⟨s(v,w), hv⟩ else 0
  let seen (v : α) : Finset (Fin 3) := (H.neighborFinset v).image (paint v)
  have hpaint (v w : α) (hv : H.Adj v w) : paint v w = color ⟨s(v,w), hv⟩ :=
    dif_pos hv
  have hsym (v w : α) (hv : H.Adj v w) : paint v w = paint w v := by
    rw [hpaint v w hv, hpaint w v hv.symm]
    exact congrArg color (Subtype.ext Sym2.eq_swap)
  have hinj (v : α) : Set.InjOn (paint v) (H.neighborFinset v : Set α) := by
    intro x hx y hy hxy
    have hx' : H.Adj v x := (H.mem_neighborFinset v x).mp hx
    have hy' : H.Adj v y := (H.mem_neighborFinset v y).mp hy
    exact local_color_injective H color v x y hx' hy'
      (by simpa only [hpaint v x hx', hpaint v y hy'] using hxy)
  have hseen (v : α) : (seen v).card = (H.neighborFinset v).card :=
    Finset.card_image_of_injOn (hinj v)
  have hne : a ≠ b := hab.ne
  have hA : H.neighborFinset a = (G.neighborFinset a).erase b := by
    ext x
    simp [H, hne, and_comm]
  have hOther (v : α) (hva : v ≠ a) (hvb : v ≠ b) :
      H.neighborFinset v = G.neighborFinset v := by
    ext x
    simp [H, hva, hvb]
  have hmissing : (seen a).card < (Finset.univ : Finset (Fin 3)).card := by
    rw [hseen, hA, Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
      card_neighborFinset_eq_degree, hcubic a]
    decide
  obtain ⟨c, _, hca⟩ := Finset.exists_mem_notMem_of_card_lt_card hmissing
  have hfull (v : α) (hva : v ≠ a) (hvb : v ≠ b) : c ∈ seen v := by
    have hs : seen v = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hseen, hOther v hva hvb, card_neighborFinset_eq_degree, hcubic v]
      rfl
    rw [hs]
    exact Finset.mem_univ c
  let M : SimpleGraph α := {
    Adj v w := H.Adj v w ∧ paint v w = c
    symm := ⟨fun v w h => ⟨h.1.symm, (hsym v w h.1).symm.trans h.2⟩⟩
    loopless := ⟨fun v h => H.loopless.irrefl v h.1⟩ }
  have hmdeg (v : α) : M.degree v = if c ∈ seen v then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hm
    · obtain ⟨w, hw, hcolor⟩ := Finset.mem_image.mp hm
      apply Finset.card_eq_one_iff_existsUnique.mpr
      refine ⟨w, (M.mem_neighborFinset v w).mpr ⟨(H.mem_neighborFinset v w).mp hw, hcolor⟩,
        ?_⟩
      intro z hz
      have hz' : H.Adj v z ∧ paint v z = c := (M.mem_neighborFinset v z).mp hz
      exact hinj v ((H.mem_neighborFinset v z).mpr hz'.1) hw (hz'.2.trans hcolor.symm)
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw' : H.Adj v w ∧ paint v w = c := (M.mem_neighborFinset v w).mp hw
      exact hm (Finset.mem_image.mpr ⟨w, (H.mem_neighborFinset v w).mpr hw'.1, hw'.2⟩)
  have hcb : c ∉ seen b := by
    intro hcb
    have filter_eq : (Finset.univ.filter fun v => Odd (M.degree v)) = Finset.univ.erase a := by
      ext v
      rw [Finset.mem_filter, Finset.mem_erase, hmdeg]
      simp only [Finset.mem_univ, true_and, and_true]
      by_cases hva : v = a
      · subst v
        simp [hca]
      · by_cases hvb : v = b
        · subst v
          simp [hcb, hva]
        · simp [hfull v hva hvb, hva]
    have hodd := M.even_card_odd_degree_vertices
    rw [filter_eq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hodd
    have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    obtain ⟨i, hi⟩ := heven
    obtain ⟨j, hj⟩ := hodd
    omega
  let liftColor (e : G.edgeSet) : Fin 3 :=
    if he : e.val = s(a,b) then c else color ⟨e.val, by
      simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨e.property, he⟩⟩
  have no_seen (v : α) (hv : v ∈ s(a,b)) : c ∉ seen v := by
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hca
    · exact hcb
  have color_seen (e : H.edgeSet) (v : α) (hv : v ∈ e.val) :
      color e ∈ seen v := by
    obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp hv
    have hw : H.Adj v w := by simpa [heq] using e.property
    apply Finset.mem_image.mpr
    exact ⟨w, (H.mem_neighborFinset v w).mpr hw,
      (hpaint v w hw).trans (congrArg color (Subtype.ext heq.symm))⟩
  refine ⟨⟨liftColor, ?_⟩⟩
  intro e f heq hf
  obtain ⟨hef, v, hev, hfv⟩ := lineGraph_adj_iff_exists.mp heq
  by_cases hed : e.val = s(a,b) <;> by_cases hfd : f.val = s(a,b)
  · exact hef (Subtype.ext (hed.trans hfd.symm))
  · simp only [liftColor, dif_pos hed, dif_neg hfd] at hf
    apply no_seen v (hed ▸ hev)
    rw [hf]
    exact color_seen _ v hfv
  · simp only [liftColor, dif_neg hed, dif_pos hfd] at hf
    apply no_seen v (hfd ▸ hfv)
    rw [← hf]
    exact color_seen _ v hev
  · simp only [liftColor, dif_neg hed, dif_neg hfd] at hf
    exact color.valid (lineGraph_adj_iff_exists.mpr ⟨
      fun h => hef (Subtype.ext (congrArg (fun edge : H.edgeSet => edge.val) h)), v, hev, hfv⟩) hf

theorem no_single_edge_deletion (e : Sym2 V) :
    ¬ (G52.deleteEdges {e}).lineGraph.Colorable 3 := by
  induction e using Sym2.ind with
  | h a b =>
      intro hc
      by_cases hab : G52.Adj a b
      · exact published_graph_not_colorable
          (colorable_of_delete_single G52 cubic (by decide) a b hab hc)
      · have hgraph : G52.deleteEdges {s(a,b)} = G52 := by
          ext v w
          simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · exact And.left
          · intro hvw
            refine ⟨hvw, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hab hvw
            · exact hab hvw.symm
        exact published_graph_not_colorable (hgraph ▸ hc)

/-- The minimum size of a finite edge set whose deletion makes G52
three-edge-colorable is two. -/
theorem minimum_deletion_is_two :
    (∃ edges : Finset (Sym2 V), edges.card = 2 ∧
      (∀ e ∈ edges, e ∈ G52.edgeSet) ∧
      (G52.deleteEdges (edges : Set (Sym2 V))).lineGraph.Colorable 3) ∧
    ∀ edges : Finset (Sym2 V), (G52.deleteEdges (edges : Set (Sym2 V))).lineGraph.Colorable 3 →
      2 ≤ edges.card := by
  refine ⟨⟨deleted, deleted_count, deleted_are_edges, remainder_colorable⟩, ?_⟩
  intro edges hc
  by_contra hn
  have hsmall : edges.card = 0 ∨ edges.card = 1 := by omega
  rcases hsmall with hzero | hone
  · have he := Finset.card_eq_zero.mp hzero
    subst edges
    rw [show ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = ∅ from Finset.coe_empty,
      deleteEdges_empty] at hc
    exact published_graph_not_colorable hc
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hone
    rw [Finset.coe_singleton] at hc
    exact no_single_edge_deletion e hc

#print axioms colorable_of_delete_single
#print axioms no_single_edge_deletion
#print axioms minimum_deletion_is_two

#print axioms labels_length
#print axioms deleted_count
#print axioms gap_check
#print axioms remainder_colorable
#print axioms deleted_are_edges
#print axioms published_graph_not_colorable

end G52EdgeDeletion
