import OMAReductions.R_Erdos1052_erdos_1052_R2

/-!
# Certified search for the odd squarefree residual of a unitary perfect number

A positive residual has at most one representation by abundancy factors of
distinct odd primes. The registered reduction already proves the maximal
prime lemma. Here it determines an executable search, whose output and
rejection are both certified.
-/

namespace UnitaryResidual

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (largest_reduced_denominator support_bound unique_squarefree_completion)

/-- The natural-number cross-product form of the residual equation. -/
def Balance (u v : ℕ) (S : Finset ℕ) : Prop :=
  u * (∏ p ∈ S, (1 + p)) = v * ∏ p ∈ S, p

def Solution (u v : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ Balance u v S

def leader (u v : ℕ) : ℕ :=
  ((u / u.gcd v).primeFactors).sup id

theorem leader_mem {u v : ℕ} (h : leader u v ≠ 0) :
    leader u v ∈ (u / u.gcd v).primeFactors := by
  let Q := (u / u.gcd v).primeFactors
  change Q.sup id ≠ 0 at h
  have hQ : Q.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    exact h rfl
  have hmax : Q.sup id = Q.max' hQ := by
    apply le_antisymm
    · exact Finset.sup_le fun p hp => Finset.le_max' Q p hp
    · exact Finset.le_sup (f := id) (Finset.max'_mem Q hQ)
  change Q.sup id ∈ Q
  rw [hmax]
  exact Finset.max'_mem Q hQ

theorem leader_dvd {u v : ℕ} (h : leader u v ≠ 0) : leader u v ∣ u :=
  (Nat.dvd_of_mem_primeFactors (leader_mem h)).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u v))

theorem division_balance {u v : ℕ} (hu : 0 < u) {S : Finset ℕ} (h : Balance u v S) :
    Balance (u / u.gcd v) (v / u.gcd v) S := by
  unfold Balance at h ⊢
  have hg := Nat.gcd_pos_of_pos_left v hu
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = (u.gcd v * (u / u.gcd v)) * (∏ p ∈ S, (1 + p)) := by ac_rfl
    _ = u * (∏ p ∈ S, (1 + p)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)]
    _ = v * ∏ p ∈ S, p := h
    _ = (u.gcd v * (v / u.gcd v)) * ∏ p ∈ S, p := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)]
    _ = _ := by ac_rfl

theorem leader_is_max {u v : ℕ} (hu : 0 < u) {S : Finset ℕ} (hS : S.Nonempty)
    (hs : Solution u v S) :
    leader u v = S.max' hS := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  have hden : (u / u.gcd v) ≠ 0 := by
    intro hzero
    have hz := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
    rw [hzero, Nat.mul_zero] at hz
    exact hu.ne' hz.symm
  obtain ⟨hm, hmax⟩ := largest_reduced_denominator hS hden
    (Nat.coprime_div_gcd_div_gcd hg) hs.1 (division_balance hu hs.2)
  exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := id) hm)

theorem balance_insert_iff {u v p : ℕ} {S : Finset ℕ} (hp : 0 < p) (hd : p ∣ u)
    (hS : p ∉ S) :
    Balance u v (insert p S) ↔ Balance (u / p * (1 + p)) v S := by
  unfold Balance
  rw [Finset.prod_insert hS, Finset.prod_insert hS]
  have lhs :
      u * ((1 + p) * ∏ q ∈ S, (1 + q)) =
        p * ((u / p * (1 + p)) * ∏ q ∈ S, (1 + q)) := by
    calc
      _ = (p * (u / p)) * ((1 + p) * ∏ q ∈ S, (1 + q)) := by
        rw [Nat.mul_div_cancel' hd]
      _ = _ := by ac_rfl
  rw [lhs, show v * (p * ∏ q ∈ S, q) = p * (v * ∏ q ∈ S, q) by ac_rfl]
  exact ⟨Nat.eq_of_mul_eq_mul_left hp, fun h => congrArg (p * ·) h⟩

theorem successor_denominator_pos {u p : ℕ} (hu : 0 < u) (hp : 0 < p) (hd : p ∣ u) :
    0 < u / p * (1 + p) := by
  have h := Nat.le_of_dvd hu hd
  exact Nat.mul_pos (Nat.div_pos h hp) (by omega)

theorem solution_eq_empty {u : ℕ} (hu : 0 < u) {S : Finset ℕ}
    (h : Solution u u S) : S = ∅ :=
  unique_squarefree_completion hu.ne' h.1 (by simp) h.2 (by simp)

/-- Decrease the fuel and the maximum allowed prime at every processed factor. -/
def search (v : ℕ) : ℕ → ℕ → ℕ → Option (Finset ℕ)
  | 0, u, _ => if u = v then some ∅ else none
  | fuel + 1, u, bound =>
    if u = v then some ∅ else
      let p := leader u v
      if 2 < p ∧ p < bound then
        (search v fuel (u / p * (1 + p)) p).map (insert p)
      else none

theorem search_sound {v : ℕ} (fuel : ℕ) {u bound : ℕ} (hu : 0 < u) {S : Finset ℕ}
    (h : search v fuel u bound = some S) :
    Solution u v S ∧ (∀ p ∈ S, p < bound) ∧ S.card ≤ fuel := by
  induction fuel generalizing u bound S with
  | zero =>
    by_cases huv : u = v
    · simp [search, huv] at h
      subst S
      simp [Solution, Balance, huv]
    · simp [search, huv] at h
  | succ fuel ih =>
    by_cases huv : u = v
    · simp [search, huv] at h
      subst S
      simp [Solution, Balance, huv]
    let p := leader u v
    by_cases hc : 2 < p ∧ p < bound
    · have hpz : p ≠ 0 := by omega
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (leader_mem hpz)
      have hd : p ∣ u := leader_dvd hpz
      have hpos := successor_denominator_pos hu hp.pos hd
      have step : search v (fuel + 1) u bound =
          (search v fuel (u / p * (1 + p)) p).map (insert p) := by
        change (if u = v then _ else if 2 < p ∧ p < bound then
          (search v fuel (u / p * (1 + p)) p).map (insert p) else _) = _
        rw [if_neg huv, if_pos hc]
      rw [step] at h
      cases hr : search v fuel (u / p * (1 + p)) p with
      | none => simp [hr] at h
      | some T =>
        have hS : insert p T = S := by simpa [hr] using h
        subst S
        obtain ⟨⟨ht, he⟩, hsmall, hcard⟩ := ih hpos hr
        have hnot : p ∉ T := fun hm => (lt_irrefl p) (hsmall p hm)
        refine ⟨⟨?_, (balance_insert_iff hp.pos hd hnot).mpr he⟩, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact ⟨hp, by omega⟩
          · exact ht q hq
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact hc.2
          · exact (hsmall q hq).trans hc.2
        · rw [Finset.card_insert_of_notMem hnot]
          omega
    · have hh : search v (fuel + 1) u bound = none := by
        unfold search
        change (if u = v then _ else if 2 < p ∧ p < bound then _ else _) = _
        rw [if_neg huv, if_neg hc]
      rw [hh] at h
      contradiction

theorem search_complete {v : ℕ} (fuel : ℕ) {u bound : ℕ} (hu : 0 < u) {S : Finset ℕ}
    (hS : Solution u v S) (hbound : ∀ p ∈ S, p < bound) (hcard : S.card ≤ fuel) :
    search v fuel u bound = some S := by
  induction fuel generalizing u bound S with
  | zero =>
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    have huv : u = v := by simpa [Balance] using hS.2
    simp [search, huv]
  | succ fuel ih =>
    by_cases huv : u = v
    · subst v
      rw [solution_eq_empty hu hS]
      simp [search]
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hS
      exact huv (by simpa [Balance] using hS.2)
    let p := leader u v
    have hmax : p = S.max' hne := leader_is_max hu hne hS
    have hm : p ∈ S := hmax ▸ Finset.max'_mem S hne
    have hp := (hS.1 p hm).1
    have hptwo : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm (hS.1 p hm).2)
    have hd : p ∣ u := leader_dvd hp.ne_zero
    let T := S.erase p
    have hnot : p ∉ T := Finset.notMem_erase p S
    have hins : insert p T = S := Finset.insert_erase hm
    have hT : Solution (u / p * (1 + p)) v T :=
      ⟨fun q hq => hS.1 q (Finset.mem_of_mem_erase hq),
        (balance_insert_iff hp.pos hd hnot).mp (hins ▸ hS.2)⟩
    have htbound : ∀ q ∈ T, q < p := by
      intro q hq
      have ⟨hqp, hqs⟩ := Finset.mem_erase.mp hq
      exact lt_of_le_of_ne (hmax.symm ▸ Finset.le_max' S q hqs) hqp
    have htcard : T.card ≤ fuel := by
      have ht := Finset.card_erase_add_one hm
      change T.card + 1 = S.card at ht
      omega
    have hrec := ih (successor_denominator_pos hu hp.pos hd) hT htbound htcard
    unfold search
    change (if u = v then _ else if 2 < p ∧ p < bound then
      (search v fuel (u / p * (1 + p)) p).map (insert p) else _) = _
    rw [if_neg huv, if_pos ⟨hptwo, hbound p hm⟩, hrec, Option.map_some, hins]

/-- Factorization of the residual balance keeps one slot per selected prime. -/
theorem valuation_ledger {u v p : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : p.Prime)
    {S : Finset ℕ} (h : Solution u v S) :
    u.factorization p + ∑ q ∈ S, (1 + q).factorization p =
      v.factorization p + if p ∈ S then 1 else 0 := by
  have nprod : (∏ q ∈ S, q) ≠ 0 :=
    (Finset.prod_pos (fun q hq => (h.1 q hq).1.pos)).ne'
  have nprod' : (∏ q ∈ S, (1 + q)) ≠ 0 :=
    (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hbook : (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (h.1 q hq).1.ne_zero)]
    calc
      _ = ∑ q ∈ S, if p = q then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        split_ifs with he
        · subst q
          exact hp.factorization_self
        · exact Nat.factorization_eq_zero_of_not_dvd
            (fun hd => he ((Nat.prime_dvd_prime_iff_eq hp (h.1 q hq).1).mp hd))
      _ = _ := by simp
  have he := congrArg (fun n : ℕ => n.factorization p) h.2
  change (u * ∏ q ∈ S, (1 + q)).factorization p =
    (v * ∏ q ∈ S, q).factorization p at he
  rw [Nat.factorization_mul hu.ne' nprod', Nat.factorization_mul hv.ne' nprod,
    Finsupp.add_apply, Finsupp.add_apply, hbook,
    Nat.factorization_prod_apply (fun q _ => by omega : ∀ q ∈ S, 1 + q ≠ 0)] at he
  exact he

/-- Every selected odd prime consumes the dyadic valuation of its successor. -/
theorem budget_identity {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {S : Finset ℕ}
    (h : Solution u v S) :
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = v.factorization 2 := by
  have hnot : 2 ∉ S := fun hm => (h.1 2 hm).2 rfl
  simpa only [hnot, if_false, add_zero] using valuation_ledger hu hv Nat.prime_two h

theorem budget_card {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {S : Finset ℕ}
    (h : Solution u v S) :
    S.card ≤ v.factorization 2 - u.factorization 2 := by
  have hbudget := budget_identity hu hv h
  have hcard : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc
      _ = ∑ p ∈ S, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨x, hx⟩ := (h.1 p hp).1.odd_of_ne_two (h.1 p hp).2
        apply Nat.prime_two.factorization_pos_of_dvd (by omega : 1 + p ≠ 0)
        omega
  omega

/-- An exact residual decision procedure with fuel from the available valuation. -/
def complete (u v : ℕ) : Option (Finset ℕ) :=
  search v (v.factorization 2 - u.factorization 2) u (u + 1)

theorem complete_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {S : Finset ℕ} :
    complete u v = some S ↔ Solution u v S := by
  constructor
  · exact fun h => (search_sound _ hu h).1
  · intro h
    apply search_complete _ hu h _ (budget_card hu hv h)
    intro p hp
    have hs := support_bound hu h.1 h.2 hp
    exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hs).2

theorem complete_none_iff {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    complete u v = none ↔ ¬ ∃ S, Solution u v S := by
  constructor
  · rintro h ⟨S, hS⟩
    have hh := (complete_iff hu hv).mpr hS
    rw [h] at hh
    contradiction
  · intro h
    cases he : complete u v with
    | none => rfl
    | some S => exact (h ⟨S, (complete_iff hu hv).mp he⟩).elim

def unitaryNumerator (b : ℕ) : ℕ :=
  ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)

/-- The registered test for a fixed exponent and powerful core. -/
def registeredTest (a c : ℕ) : Prop :=
  let b := 2 ^ a * c
  let u := unitaryNumerator b
  5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ Balance u (2 * b) S

/-- Recover the unique support, then check the constraints specific to the catalogue. -/
def passes (a c : ℕ) : Bool :=
  let b := 2 ^ a * c
  match complete (unitaryNumerator b) (2 * b) with
  | none => false
  | some S => decide (5 ≤ a ∧ 4 ≤ S.card ∧ ∀ p ∈ S, ¬ p ∣ b)

theorem passes_iff {a c : ℕ} (hc : 0 < c) : passes a c = true ↔ registeredTest a c := by
  let b := 2 ^ a * c
  let u := unitaryNumerator b
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 < 2 * b := by omega
  have hu : 0 < u := Finset.prod_pos (fun _ _ => by positivity)
  change (match complete u (2 * b) with
    | none => false
    | some S => decide (5 ≤ a ∧ 4 ≤ S.card ∧ ∀ p ∈ S, ¬ p ∣ b)) = true ↔
      5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ Balance u (2 * b) S
  cases he : complete u (2 * b) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, S, _, hS, hpr, hbal⟩
    apply (complete_none_iff hu hv).mp he
    exact ⟨S, fun p hp => ⟨(hpr p hp).1, by have := (Finset.mem_Icc.mp (hS hp)).1; omega⟩, hbal⟩
  | some S =>
    obtain ⟨hprime, hbal⟩ := (complete_iff hu hv).mp he
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hcard, hcop⟩
      exact ⟨ha, S, hcard, support_bound hu hprime hbal,
        fun p hp => ⟨(hprime p hp).1, hcop p hp⟩, hbal⟩
    · rintro ⟨ha, T, hcard, ht, hpr, heq⟩
      have hprime' : ∀ p ∈ T, p.Prime ∧ p ≠ 2 :=
        fun p hp => ⟨(hpr p hp).1, by have := (Finset.mem_Icc.mp (ht hp)).1; omega⟩
      have hst := unique_squarefree_completion hu.ne' hprime hprime' hbal heq
      subst T
      exact ⟨ha, hcard, fun p hp => (hpr p hp).2⟩

theorem registered_H2_iff :
    OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
      ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        {a : ℕ | passes a c = true}.Finite := by
  have eq (c : ℕ) (hc : Odd c) : {a : ℕ | passes a c = true} =
      {a : ℕ | registeredTest a c} := by
    ext a
    apply passes_iff
    obtain ⟨i, hi⟩ := hc
    omega
  constructor
  · intro h c hc hpower
    rw [eq c hc]
    exact h c hc hpower
  · intro h c hc hpower
    change {a : ℕ | registeredTest a c}.Finite
    rw [← eq c hc]
    exact h c hc hpower

#print axioms complete_iff
#print axioms complete_none_iff
#print axioms registered_H2_iff

end UnitaryResidual
