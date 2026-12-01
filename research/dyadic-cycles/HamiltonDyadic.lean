import Close
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log

open SimpleGraph
namespace DyadicHamilton

def exponent (n : ℕ) := Nat.log 2 (6*n) + 1
def Q (n : ℕ) := 2^(exponent n)
def padding (n : ℕ) := Q n - 3*(n-1) - 1

theorem bounds {n : ℕ} (hn : 0 < n) : 6*n < Q n ∧ Q n ≤ 12*n := by
  have hi := Nat.pow_log_le_self 2 (by omega : 6*n ≠ 0)
  exact ⟨Nat.lt_pow_succ_log_self (by decide) _,by unfold Q exponent; rw [pow_succ]; omega⟩

private theorem no_three (k : ℕ) : ¬ 3 ∣ 2^k := fun h =>
  (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

private theorem powers_separated {p k : ℕ} (hu : 2^p ≤ 2^k) (hl : 2^k < 2*2^p) : p=k := by
  have h₁ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  have h₂ : p+1 ≤ k → False := by
    intro h
    have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr h
    rw [pow_succ] at hx
    omega
  exact le_antisymm h₁ (Nat.le_of_not_gt h₂)

/-- The constructed graph has a power-of-two simple cycle exactly when the input has a
Hamiltonian path with its prescribed endpoints. The chain uses padding(n)+1 edges. -/
theorem hamilton_iff_dyadic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V) :
    (∃ p : G.Walk s t, p.IsHamiltonian) ↔
    ∃ k ≥ 2, HasCycleLength (gadget G s t (padding (Fintype.card V))) (2^k) := by
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
  have hq := (bounds hn).1
  have hm : 0 < padding n := by unfold padding; omega
  have hbal : padding n+1+3*(n-1) = Q n := by unfold padding; omega
  have hex : 2 ≤ exponent n := by
    unfold exponent
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ 6*n by omega)
    omega
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨exponent n,hex,(spectrum G s t hm (show 3 ≤ Q n by omega) (no_three _)).mpr ?_⟩
    exact ⟨p,hp.isPath, by rw [hp.length_eq]; exact hbal.symm⟩
  · rintro ⟨k,hk,hc⟩
    have hlo : 3 ≤ 2^k := le_trans (by decide : 3 ≤ 2^2)
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr hk)
    obtain ⟨p,hp,h⟩ := (spectrum G s t hm hlo (no_three k)).mp hc
    have plen : p.length < n := hp.length_lt
    have e := powers_separated (k := exponent n) (p := k)
      (show 2^k ≤ Q n by omega) (show Q n < 2*2^k by omega)
    have h' : 2^k = Q n := congrArg (fun i => 2^i) e
    exact ⟨p,Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp,by change p.length=n-1; omega⟩⟩

@[instance_reducible] def earFintype {V : Type*} [Fintype V] (G : SimpleGraph V) (s : V) :
    (m : ℕ) → Fintype (ear G s m).U
  | 0 => inferInstanceAs (Fintype V)
  | m+1 =>
    let _ := earFintype G s m
    inferInstanceAs (Fintype (Option (ear G s m).U))

theorem ear_size {V : Type*} [Fintype V] (G : SimpleGraph V) (s : V) (m : ℕ) :
    @Fintype.card (ear G s m).U (earFintype G s m) = Fintype.card V + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let := earFintype G s m
    change Fintype.card (Option (ear G s m).U) = _
    rw [Fintype.card_option,ih]
    omega

theorem gadget_size {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) (m : ℕ) :
    @Fintype.card (coreEar G s m).U (earFintype (sub G) (old G s) m) =
      Fintype.card V + 2 * G.edgeFinset.card + m := by
  unfold coreEar
  rw [ear_size]
  simp [Point,G.dart_card_eq_twice_card_edges]

end DyadicHamilton
#print axioms DyadicHamilton.hamilton_iff_dyadic
#print axioms DyadicHamilton.gadget_size
