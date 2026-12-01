import Transfer

/-! Concrete star labellings for the Petersen graph (two-element subsets of a five-set)
and the registered 52-vertex graph of Goedgebeur et al. The companion identification
file checks each star against the upstream graphs. The parity templates are read as
bit sets in the corresponding order of edges. -/
namespace TriangleTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def petersenStar : Fin 10 → Finset (Fin 15) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]

def g52Star : Fin 52 → Finset (Fin 78) :=
  ![{0, 3, 76}, {0, 1, 4}, {1, 2, 5}, {2, 6, 21}, {3, 7, 9}, {4, 8, 72}, {5, 7, 20}, {6, 8, 9}, {10, 13, 20}, {10, 11, 14}, {11, 12, 15}, {12, 16, 73}, {13, 17, 19}, {14, 18, 22}, {15, 17, 77}, {16, 18, 19}, {21, 22, 69}, {23, 26, 72}, {23, 24, 27}, {24, 25, 28}, {25, 29, 44}, {26, 30, 32}, {27, 31, 74}, {28, 30, 43}, {29, 31, 32}, {33, 36, 43}, {33, 34, 37}, {34, 35, 38}, {35, 39, 75}, {36, 40, 42}, {37, 41, 45}, {38, 40, 73}, {39, 41, 42}, {44, 45, 70}, {46, 49, 74}, {46, 47, 50}, {47, 48, 51}, {48, 52, 67}, {49, 53, 55}, {50, 54, 76}, {51, 53, 66}, {52, 54, 55}, {56, 59, 66}, {56, 57, 60}, {57, 58, 61}, {58, 62, 77}, {59, 63, 65}, {60, 64, 68}, {61, 63, 75}, {62, 64, 65}, {67, 68, 71}, {69, 70, 71}]

private def petersenMask : Fin 10 → Fin 4 → Nat :=
  ![![655, 3345, 12372, 18530], ![8314, 4769, 3345, 17548], ![4561, 8970, 18530, 17548], ![9804, 4769, 3345, 18530], ![6921, 12372, 18530, 17548], ![25865, 12372, 18530, 4769], ![10914, 17548, 12372, 3345], ![21140, 8970, 3345, 18530], ![13586, 4769, 17548, 18530], ![13092, 3345, 18530, 17548]]

private def g52Mask : Fin 4 → Nat :=
  ![11833955095130546768138, 24948672062307539477025, 265448827756378414666260, 290444719697741950227650]

private def petUse (z : Fin 10) (i : Fin 4) (e : Fin 15) : Bool := (petersenMask z i).testBit e
private def gUse (i : Fin 4) (e : Fin 78) : Bool := (g52Mask i).testBit e

private lemma pet_degrees : ∀ z i w,
    ((petersenStar w).filter fun e => petUse z i e = true).card =
      (if w = z ∧ i = 0 then 3 else 1) := by decide +kernel

private lemma pet_mult : ∀ z e, (∃ i, petUse z i e = true) ∧
    (Finset.univ.filter fun i => petUse z i e = true).card ≤ 2 := by decide +kernel

private lemma g_degree : ∀ i w, ((g52Star w).filter fun e => gUse i e = true).card = 1 := by
  decide +kernel

private lemma g_mult : ∀ e, (∃ i, gUse i e = true) ∧
    (Finset.univ.filter fun i => gUse i e = true).card ≤ 2 := by decide +kernel

/-- All Petersen-colourable graphs meet the conjectured bound. -/
theorem petersen_expansion {n m : ℕ} (G : Graph (Fin n) (Fin m)) (col : HasStarMap G petersenStar) :
    ExpansionBound G := by
  apply of_templates G petersenStar col petUse
  · intro z i w
    rw [pet_degrees]
    split <;> decide
  · intro z i w h
    rw [pet_degrees] at h
    split at h
    · exact (by assumption : w = z ∧ i = 0).1
    · contradiction
  · exact pet_mult

/-- For all G52-colourable multigraphs, four perfect matchings give zero defects. -/
theorem g52_four_matchings {n m : ℕ} (G : Graph (Fin n) (Fin m)) (col : HasStarMap G g52Star) :
    ∃ J, IsParityCover G J ∧
      (∀ i, ∀ v ∈ G.vertexSet, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 1) ∧
      {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3} = ∅ :=
  of_four_matchings G g52Star col gUse g_degree g_mult

theorem g52_expansion {n m : ℕ} (G : Graph (Fin n) (Fin m)) (col : HasStarMap G g52Star) :
    ExpansionBound G := by
  obtain ⟨J,hj,_,empty⟩ := g52_four_matchings G col
  exact ⟨J, hj, by rw [empty]; simp⟩

theorem exclude_both {n m : ℕ} (G : Graph (Fin n) (Fin m)) (h : ¬ ExpansionBound G) :
    ¬ HasStarMap G petersenStar ∧ ¬ HasStarMap G g52Star :=
  ⟨fun p => h (petersen_expansion G p), fun q => h (g52_expansion G q)⟩
end TriangleTransfer
#print axioms TriangleTransfer.petersen_expansion
#print axioms TriangleTransfer.g52_four_matchings
#print axioms TriangleTransfer.exclude_both
