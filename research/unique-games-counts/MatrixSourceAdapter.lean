import MatrixCatalogueAdapter
import MatrixSourceImports

/-! Transport of the 3-XOR source, byte encoding and satisfaction fractions. -/

namespace MatrixCatalogueAdapter
open OAI.UniqueGamesTheorem.Reduction
open OAI.UniqueGamesTheorem.Foundations
open OAI.UniqueGamesTheorem.Soundness.IncidenceExtraction (Incidence xorTriple)

def equation {n : ℕ} (e : Row n) : CloneGap.Equation (Fin n) :=
  ⟨e.1, e.2.1, e.2.2.1, e.2.2.2⟩

def input (t : Table) : SourceEncoding.Input :=
  ⟨t.1, t.2.val.map equation, fun h => t.2.property (List.map_eq_nil_iff.mp h)⟩

theorem source_bits (t : Table) : SourceEncoding.inputBits (input t) = bits t := by
  simp only [SourceEncoding.inputBits, SourceEncoding.inputWords, encodeWords_eq, input, bits,
    List.length_map, List.flatMap_map]
  rfl

def actualSource (t : Table) : ActualSource.Source :=
  ActualSource.Source.ofList (input t).equations (input t).nonempty

def actualIncidence (S : ActualSource.Source) :
    Incidence (Fin S.occurrences) (Fin S.variables) where
  name := ActualGame.names S
  rhs i := (S.equation i).rhs

theorem source_length (t : Table) : (actualSource t).occurrences = t.2.val.length :=
  List.length_map equation

theorem source_row (t : Table) (i : Fin (actualSource t).occurrences) :
    (actualSource t).equation i = equation t.2.val[i.cast (source_length t)] := by
  exact List.getElem_map equation (h := i.isLt)

theorem actual_distinct (t : Table) (ht : distinct t) :
    (actualSource t).DistinctNames := by
  intro i
  rw [source_row]
  exact ht t.2.val[i.cast (source_length t)] (List.getElem_mem (i.cast (source_length t)).isLt)

theorem actual_failure (t : Table) (a : Fin t.1 → Bool) :
    (actualSource t).failure a = failure t a := by
  unfold ActualSource.Source.failure failure
  simp only [Finset.expect, Finset.card_univ, Fintype.card_fin, source_length]
  congr 1
  exact Fintype.sum_equiv (finCongr (source_length t)) _ _ (fun i => by
    change (if CloneGap.satisfied ((actualSource t).equation i) a then 0 else 1) = _
    rw [source_row]
    rfl)

theorem actual_incidence (t : Table)
    (i : Fin (actualSource t).occurrences) (j : Fin 3) :
    (actualIncidence (actualSource t)).name i j =
      (incidence t).name (i.cast (source_length t)) j := by
  unfold actualIncidence ActualGame.names incidence
  dsimp only
  rw [source_row]
  rfl

theorem actual_incidence_rhs (t : Table)
    (i : Fin (actualSource t).occurrences) :
    (actualIncidence (actualSource t)).rhs i =
      (incidence t).rhs (i.cast (source_length t)) := by
  change ((actualSource t).equation i).rhs = _
  rw [source_row]
  rfl

/-- The upstream parity optimum with uniform weights expanded. -/
noncomputable def actualParityValue (S : ActualSource.Source) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a : Fin S.variables → Bool =>
    ∑ i : Fin S.occurrences,
      if decide (xorTriple (fun j => a ((actualIncidence S).name i j)) = (actualIncidence S).rhs i)
        then 1 / (Fintype.card (Fin S.occurrences) : ℝ) else 0

theorem actual_parity_value (t : Table) :
    actualParityValue (actualSource t) = parityValue t := by
  unfold actualParityValue parityValue
  apply congrArg (Finset.univ.sup' Finset.univ_nonempty)
  funext a
  refine Fintype.sum_equiv (finCongr (source_length t)) _ _ ?_
  intro i
  simp only [Fintype.card_fin, source_length, actual_incidence, actual_incidence_rhs]
  rfl

theorem source_machine {q : ℕ} {f : SourceEncoding.Input → Target.Instance q}
    (m : Turing.TM2ComputableInPolyTime SourceEncoding.inputBits Complexity.gameBits f)
    (hm : Complexity.MachineFiniteAlphabet.FiniteAlphabet m.tm) :
    OMA.S_wp_unique_games_conjecture.PolyTime bits Complexity.gameBits (f ∘ input) := by
  refine ⟨{m with outputsFun := ?_}, hm⟩
  intro t
  rw [← source_bits t]
  exact m.outputsFun (input t)

/-- The three matrix guarantees and the actual finite-stack machine supply a catalogue certificate. -/
noncomputable def of_encoded_machine (p : ℚ) (k s : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (c : Fin (2 ^ s) ≃ (Fin s → ZMod 2))
    (f : SourceEncoding.Input → Target.Instance (2 ^ s))
    (m : Turing.TM2ComputableInPolyTime SourceEncoding.inputBits Complexity.gameBits f)
    (hm : Complexity.MachineFiniteAlphabet.FiniteAlphabet m.tm)
    (translations : ∀ t : Table,
      OAI.UniqueGamesTheorem.Integration.TranslationTarget.IsTranslationInstance c (f (input t)))
    (complete : ∀ (t : Table) (a : Fin t.1 → Bool) (ξ : ℚ),
      (actualSource t).failure a ≤ ξ →
      1 - ((k : ℝ) * (ξ : ℝ) + (p : ℝ) / 2) ≤ value (f (input t)))
    (sound : ∀ t : Table, (actualSource t).DistinctNames →
      actualParityValue (actualSource t) ≤ (4 : ℝ) / 5 →
      value (f (input t)) ≤ (99 : ℝ) / 100) :
    MatrixCertificate p where
  k := k
  s := s
  k_pos := hk
  s_pos := hs
  c := c
  run := f ∘ input
  machine := source_machine m hm
  translations := translations
  completeness t a ξ hf := complete t a ξ (by rwa [actual_failure])
  soundness t ht hp := sound t (actual_distinct t ht) (by rwa [actual_parity_value])

#print axioms of_encoded_machine
#print axioms actual_parity_value
#print axioms source_machine
#print axioms actual_failure
#print axioms actual_incidence
#print axioms actual_incidence_rhs
#print axioms actual_distinct

end MatrixCatalogueAdapter
