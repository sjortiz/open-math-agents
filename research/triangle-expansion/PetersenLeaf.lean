import OMAReductions.R_arxiv_2504_19201_R2

/-! Four parity sets on the Petersen graph for each of the ten possible exceptional vertices. -/
namespace PetersenExpansionCertificate

private def star : Fin 10 → Finset (Fin 15) :=
  ![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {6, 9, 10}, {3, 11, 12}, {0, 13, 14}, {7, 11, 13}, {4, 9, 14}, {1, 10, 12}, {2, 5, 8}]

private def mask : Fin 10 → Fin 4 → Nat :=
  ![![655, 3345, 12372, 18530], ![8314, 4769, 3345, 17548], ![4561, 8970, 18530, 17548], ![9804, 4769, 3345, 18530], ![6921, 12372, 18530, 17548], ![25865, 12372, 18530, 4769], ![10914, 17548, 12372, 3345], ![21140, 8970, 3345, 18530], ![13586, 4769, 17548, 18530], ![13092, 3345, 18530, 17548]]

private def row (z : Fin 10) (i : Fin 4) : Finset (Fin 15) :=
  Finset.univ.filter fun e => (mask z i).testBit e.val

private theorem sizes : ∀ z i w, ((star w) ∩ row z i).card =
    if w = z ∧ i = 0 then 3 else 1 := by decide +kernel

private theorem edges : ∀ z (e : Fin 15), (∃ i, e ∈ row z i) ∧
    (Finset.univ.filter fun i => e ∈ row z i).card ≤ 2 := by decide +kernel

end PetersenExpansionCertificate

open PetersenExpansionCertificate in
theorem OMA.solution : OMA.R_arxiv_2504_19201_R2.H1 :=
  fun z => ⟨row z, sizes z, edges z⟩
