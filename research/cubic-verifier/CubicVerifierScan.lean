import CubicColorCertificate

/-! Row-major validation and coloring checks. A row tests each of the three
color-class sizes separately, eliminating the third vertex loop of the
specification. Arrays provide direct access to transposed entries. -/
namespace CubicVerifierScan

open CubicColorCertificate

private def every {n : ℕ} (p : Fin n → Bool) := (List.finRange n).all p

private theorem every_spec {n : ℕ} (p : Fin n → Bool) :
    every p = true ↔ ∀ i, p i = true := by simp [every]

private def count {n : ℕ} (p : Fin n → Bool) := (List.finRange n).countP p

private theorem count_card {n : ℕ} (p : Fin n → Bool) :
    count p = (Finset.univ.filter (fun i => p i = true)).card := by
  simpa [count] using
    ((List.nodup_finRange n).card_eq_countP (P := fun i => p i = true)).symm

private def atMostOne {n : ℕ} (p : Fin n → Bool) : Bool := decide (count p ≤ 1)

private theorem atMostOne_spec {n : ℕ} (p : Fin n → Bool) :
    atMostOne p = true ↔ ∀ i j, p i = true → p j = true → i = j := by
  simp only [atMostOne, decide_eq_true_eq, count_card, Finset.card_le_one,
    Finset.mem_filter, Finset.mem_univ, true_and]
  grind

private def pos {n : ℕ} (u v : Fin n) : ℕ := (finProdFinEquiv (u,v)).val

private def adjacent {n : ℕ} (data : Array Bool) (u v : Fin n) : Bool :=
  data[pos u v]?.getD false

private def color {n : ℕ} (data : Array Bool) (u v : Fin n) : Fin 3 :=
  if data[pos u v]?.getD false then 0
  else if data[n*n + pos u v]?.getD false then 1 else 2

private theorem color_eq {n : ℕ} (w : List Bool) (u v : Fin n) :
    color w.toArray u v = colorAt w u v := by
  simp only [color, List.getElem?_toArray, colorAt]
  rfl

/-- The proper-color condition is checked by three counts per row. -/
private def rowColors {n : ℕ} (adj : Fin n → Fin n → Bool)
    (paint : Fin n → Fin n → Fin 3) (u : Fin n) : Bool :=
  every (fun v => !adj u v || decide (paint u v = paint v u)) &&
  every (fun c : Fin 3 => atMostOne (fun v => adj u v && decide (paint u v = c)))

private theorem rowColors_spec {n : ℕ} (adj : Fin n → Fin n → Bool)
    (paint : Fin n → Fin n → Fin 3) (u : Fin n) :
    rowColors adj paint u = true ↔
    (∀ v, adj u v = true → paint u v = paint v u) ∧
    ∀ v w, adj u v = true → adj u w = true → v ≠ w → paint u v ≠ paint u w := by
  simp only [rowColors, Bool.and_eq_true, every_spec, atMostOne_spec,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨fun v h => (hs v).resolve_left (by simp [h]), ?_⟩
    intro v w hv hw hn he
    exact hn (hc (paint u w) v w ⟨hv, he⟩ ⟨hw,rfl⟩)
  · rintro ⟨hs, hc⟩
    refine ⟨fun v => ?_, ?_⟩
    · cases h : adj u v <;> simp [h, hs]
    · rintro c v w ⟨hv,hvc⟩ ⟨hw,hwc⟩
      by_contra hn
      exact hc v w hv hw hn (hvc.trans hwc.symm)

def colorScan (word cert : List Bool) : Bool :=
  let n := order word
  let mat := (word.drop (n+1)).toArray
  let planes := cert.toArray
  decide (cert.length = 2*n*n) &&
    every (rowColors (adjacent (n := n) mat) (color planes))

theorem colorScan_eq (word cert : List Bool) : colorScan word cert = verify word cert := by
  apply Bool.eq_iff_iff.mpr
  simp only [colorScan, Bool.and_eq_true, every_spec, rowColors_spec, decide_eq_true_eq]
  let n := order word
  let adj := adjacent (n := n) (word.drop (n+1)).toArray
  change (_ ∧ ∀ u : Fin n, _) ↔
    decide (cert.length = 2*n*n ∧
      (∀ u v, (word.drop (n+1))[pos u v]?.getD false = true →
        colorAt cert (n := n) u v = colorAt cert v u) ∧
      ∀ u v w, (word.drop (n+1))[pos u v]?.getD false = true →
        (word.drop (n+1))[pos u w]?.getD false = true → v ≠ w →
        colorAt cert (n := n) u v ≠ colorAt cert u w) = true
  simp only [n, adjacent, List.getElem?_toArray, color_eq, decide_eq_true_eq]
  grind

/-- Format checks precede entry access so malformed dimensions do not cause
quadratic scans of a short adjacency payload. -/
def validScan (word : List Bool) : Bool :=
  let n := order word
  let bits := word.drop (n+1)
  if word.take (n+1) = List.replicate n true ++ [false] ∧ bits.length = n*n then
    let adj := adjacent (n := n) bits.toArray
    every (fun u => !adj u u &&
      every (fun v => decide (adj u v = adj v u)) &&
      decide (count (adj u) = 3))
  else false

theorem validScan_eq (word : List Bool) : validScan word = valid word := by
  apply Bool.eq_iff_iff.mpr
  let n := order word
  let bits := word.drop (n+1)
  let adj := adjacent (n := n) bits.toArray
  change (if word.take (n+1) = List.replicate n true ++ [false] ∧ bits.length = n*n then
      every (fun u => !adj u u && every (fun v => decide (adj u v = adj v u)) &&
        decide (count (adj u) = 3)) else false) = true ↔
    decide (word.take (n+1) = List.replicate n true ++ [false] ∧ bits.length = n*n ∧
      (∀ u : Fin n, bits[pos u u]?.getD false = false) ∧
      (∀ u v : Fin n, bits[pos u v]?.getD false = bits[pos v u]?.getD false) ∧
      (∀ u : Fin n, (Finset.univ.filter fun v : Fin n =>
        bits[pos u v]?.getD false = true).card = 3)) = true
  split_ifs with h
  · simp only [every_spec, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, count_card,
      adj, adjacent, List.getElem?_toArray]
    grind
  · simp only [decide_eq_true_eq, false_iff]
    grind

def complementScan (word cert : List Bool) : Bool :=
  if validScan word then colorScan word cert else cert.isEmpty

theorem complementScan_eq (word cert : List Bool) :
    complementScan word cert = verifyComplement word cert := by
  simp only [complementScan, verifyComplement, validScan_eq, colorScan_eq]

theorem complementScan_spec (word : List Bool) :
    (∃ cert, complementScan word cert = true) ↔ CubicProofLanguage.language word = false := by
  simpa only [complementScan_eq] using verified_complement_iff word

/-- In a complete scan there are n diagonal probes, at most 3n² probes for
validity (two for symmetry and one for row degree per cell), and at most
14n² for coloring (one adjacency plus two color lookups of two bits each
for symmetry, and three adjacency-plus-color counts costing three apiece).
This counts payload-array bit probes. It excludes header/length/list
operations, integer arithmetic, and TM head movements. A failed matrix
length check incurs no payload probes in complementScan. -/
def payloadProbeBudget (word : List Bool) : ℕ :=
  let n := order word
  if (word.drop (n+1)).length = n*n then n + 17*n*n else 0

private theorem order_le_length (word : List Bool) : order word ≤ word.length := by
  induction word with
  | nil => rfl
  | cons b s ih => cases b <;> simp [order]; omega

theorem probeBudget_le (word : List Bool) : payloadProbeBudget word ≤ 18 * word.length := by
  simp only [payloadProbeBudget]
  split_ifs with h
  · have hn := order_le_length word
    have hnn : order word * order word ≤ word.length := by
      rw [← h, List.length_drop]
      omega
    rw [Nat.mul_assoc]
    omega
  · omega

#print axioms colorScan_eq
#print axioms complementScan_spec
#print axioms probeBudget_le
end CubicVerifierScan
