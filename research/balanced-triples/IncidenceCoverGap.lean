import IncidenceCoverEncoding

namespace IncidenceCoverGraph
open BalancedMeans BinaryTripleObjective IncidenceTripleObjective

variable {c r k : ℕ} (row : Fin c → Fin 3 → Fin r)

private def twins : Points c r → ℕ
  | .slot _ _ => 0
  | .left _ | .right _ => 1

private def missing (a b : Points c r) := if (graph row).Adj a b then 0 else 1

private theorem parity_local (inj : ∀ a, Function.Injective (row a)) (x y z : Points c r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : missing row x y + missing row x z + missing row y z ≤ 1) :
    twins x + twins y + twins z = 2 * ((twins x + twins y + twins z) / 2) +
      (missing row x y + missing row x z + missing row y z) := by
  cases x <;> cases y <;> cases z <;>
    simp only [missing, graph, adjacent, twins] at * <;> split_ifs at * <;> grind

private theorem total_twins : (∑ v : Points c r, twins v) = 2 * r := by
  let e : (Fin c × Fin 3) ⊕ (Fin r ⊕ Fin r) ≃ Points c r := {
    toFun := fun | .inl (a,i) => .slot a i | .inr (.inl b) => .left b | .inr (.inr b) => .right b
    invFun := fun | .slot a i => .inl (a,i) | .left b => .inr (.inl b) | .right b => .inr (.inr b)
    left_inv := by rintro (⟨_,_⟩|(_|_)) <;> rfl
    right_inv := by rintro (⟨_,_⟩|⟨_⟩|⟨_⟩) <;> rfl }
  rw [← Equiv.sum_comp e twins]
  simp [Fintype.sum_sum_type, e, twins, two_mul]

variable (balance : c * 3 + (r + r) = k * 3)

theorem deficit_ne_one (inj : ∀ a, Function.Injective (row a)) (p : Layout k 3) :
    deficit (indexedGraph row (finLabels balance)) p ≠ 1 := by
  let q := p.trans (finLabels balance)
  let m (i : Fin k) := missing row (q (i,0)) (q (i,1)) +
    missing row (q (i,0)) (q (i,2)) + missing row (q (i,1)) (q (i,2))
  let t (i : Fin k) := twins (q (i,0)) + twins (q (i,1)) + twins (q (i,2))
  change (∑ i, m i) ≠ 1
  intro h
  have hpar (i : Fin k) : t i = 2 * (t i / 2) + m i := by
    have hm := Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
    apply parity_local row inj
    all_goals first | exact fun he => by simpa using congrArg Prod.snd (q.injective he)
                    | change m i ≤ 1; omega
  have ht : (∑ i, t i) = 2*r := by
    calc
      _ = ∑ i, ∑ j : Fin 3, twins (q (i,j)) := by simp [t, Fin.sum_univ_three]
      _ = ∑ v : Points c r, twins v := by rw [← Fintype.sum_prod_type (fun ij : Fin k × Fin 3 => twins (q ij))]; exact Equiv.sum_comp q twins
      _ = _ := total_twins
  rw [Finset.sum_congr rfl (fun i _ => hpar i)] at ht
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h] at ht
  omega


/-- An exact-cover NO instance incurs at least two missing pairs in every layout. -/
theorem no_cover_energy_gap (inj : ∀ a, Function.Injective (row a))
    (reg : ∀ b, (occurrences row b).card = 3) (no : ¬ ExactCover row) (p : Layout k 3) :
    6 * (k : ℝ) + 4 / 3 ≤ euclideanEnergy (realPoints (explicitBits row balance)) p := by
  obtain ⟨edges,bits⟩ := exists_incidence_eq_explicit row balance reg
  let G := indexedGraph row (finLabels balance)
  have deg (v) : G.degree v = 4 :=
    ((SimpleGraph.Iso.comap (finLabels balance) (graph row)).degree_eq v).symm.trans
      (four_regular row reg _)
  have outside : ¬ euclideanEnergy (realPoints (explicitBits row balance)) p ≤ 6*k :=
    fun hp => no ((exactCover_iff_explicitSSE row balance inj reg).mpr ⟨p,hp⟩)
  rw [← bits] at outside ⊢
  have identity := energy_eq G edges p 4 deg
  norm_num at identity
  have hpos : deficit G p ≠ 0 := by
    intro h
    simp [h] at identity
    exact outside identity.le
  have hone := deficit_ne_one row balance inj p
  change deficit G p ≠ 1 at hone
  have atLeast : 2 ≤ deficit G p := by omega
  have realBound : (2 : ℝ) ≤ (deficit G p : ℝ) := by exact_mod_cast atLeast
  linarith

/-- The open interval above the exact-cover baseline preserves the decision answer. -/
theorem exactCover_iff_below_gap (inj : ∀ a, Function.Injective (row a))
    (reg : ∀ b, (occurrences row b).card = 3) :
    ExactCover row ↔ ∃ p : Layout k 3,
      euclideanEnergy (realPoints (explicitBits row balance)) p < 6 * (k : ℝ) + 4 / 3 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (exactCover_iff_explicitSSE row balance inj reg).mp h
    exact ⟨p, by linarith⟩
  · rintro ⟨p, hp⟩
    by_contra hn
    exact (not_lt_of_ge (no_cover_energy_gap row balance inj reg hn p)) hp

#print axioms exactCover_iff_below_gap
#print axioms deficit_ne_one
#print axioms no_cover_energy_gap

end IncidenceCoverGraph
