import SolvableMatching

/-! Dyadic cycles arising from two free orbits of an odd-order group of graph automorphisms. -/

open SimpleGraph

namespace OddOrbits

/-- The regular odd-group matching theorem, applied to three orbital edges.
Only freeness on the two displayed orbits is required. -/
theorem three_translates {A V : Type} [Group A] [Finite A] [Group.IsSolvable A] [MulAction A V]
    (G : SimpleGraph V) (oddA : Odd (Nat.card A))
    (pres : ∀ g : A, ∀ ⦃u v⦄, G.Adj u v → G.Adj (g • u) (g • v))
    (x y : V) (fx : Function.Injective (fun g : A => g • x))
    (fy : Function.Injective (fun g : A => g • y))
    (disjoint : ∀ g h : A, g • x ≠ h • y)
    (a b : A) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (xy : G.Adj x y) (xa : G.Adj x (a⁻¹ • y)) (xb : G.Adj x (b⁻¹ • y)) :
    ∃ k : ℕ, 2 ≤ k ∧ 25^k ≤ 625*(Nat.card A)^4 ∧ cycleGraph (2^k) ⊑ G := by
  classical
  let T := Subgroup.closure ({a,b} : Set A)
  let a' : T := ⟨a,Subgroup.subset_closure (by simp)⟩
  let b' : T := ⟨b,Subgroup.subset_closure (by simp)⟩
  have gen : Subgroup.closure ({a',b'} : Set T) = ⊤ := by
    rw [← Subgroup.closure_closure_coe_preimage (k := {a,b})]
    congr 1
    ext z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_preimage]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  obtain ⟨k,hk,cap,cycle⟩ := solvableMatching (oddA.of_dvd_nat T.card_subgroup_dvd_card)
    a' b' (fun h => ha (congrArg Subtype.val h)) (fun h => hb (congrArg Subtype.val h))
    (fun h => hab (congrArg Subtype.val h)) gen
  let site (p : Bool × T) : V := if p.1 then (p.2.val)⁻¹ • y else (p.2.val)⁻¹ • x
  have inj : Function.Injective site := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    cases i <;> cases j
    · exact congrArg (Prod.mk false) (Subtype.ext (inv_injective (fx h)))
    · exact (disjoint _ _ h).elim
    · exact (disjoint _ _ h.symm).elim
    · exact congrArg (Prod.mk true) (Subtype.ext (inv_injective (fy h)))
  have forward {u v : Bool × T} (hu : u.1=false) (hv : v.1=true)
      (h : v.2=u.2 ∨ v.2=a'*u.2 ∨ v.2=b'*u.2) : G.Adj (site u) (site v) := by
    simp only [site,hu,hv,Bool.false_eq_true,↓reduceIte]
    rcases h with h|h|h
    · rw [h]
      exact pres _ xy
    · rw [h]
      simpa [a',mul_smul] using pres u.2.val⁻¹ xa
    · rw [h]
      simpa [b',mul_smul] using pres u.2.val⁻¹ xb
  refine ⟨k,hk,cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.card_le_card_of_injective Subtype.val T.subtype_injective) _)),cycle.trans ⟨⟨⟨site,?_⟩,inj⟩⟩⟩
  intro u v h
  rcases h with ⟨_,h|h⟩
  · exact forward h.1 h.2.1 h.2.2
  · exact (forward h.1 h.2.1 h.2.2).symm

end OddOrbits
#print axioms OddOrbits.three_translates
