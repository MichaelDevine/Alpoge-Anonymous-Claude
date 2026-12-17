import Proofs.General.AuxLemmas639

namespace aux_sym_5167.AuxNs5216.AuxNs6169

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem iff_of_alg_hom_lem_13 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) ≤ O.valuation (τ b) ↔ O.valuation a ≤ O.valuation b := by
  have h1 : ∀ c d : E, d ≠ 0 → (O.valuation c ≤ O.valuation d ↔ c / d ∈ O) := fun c d hd => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hd)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hb' : τ b ≠ 0 := by simpa using hb
    rw [h1 _ _ hb', h1 _ _ hb, ← map_div₀, hτ]

private theorem iff_of_alg_hom_lem_31 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) < O.valuation (τ b) ↔ O.valuation a < O.valuation b := by
  rw [← not_le, ← not_le, iff_of_alg_hom_lem_13 O τ hτ]

theorem aux_eq_lem_1249 [FiniteDimensional K E] (O : ValuationSubring E) (σ : E ≃ₐ[K] E)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) (x : E) : O.valuation (σ x) = O.valuation x := by
  have aux_sym_5406 : ∀ n : ℕ, ∀ y, (σ ^ n) y ∈ O ↔ y ∈ O := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ]
  have aux_sym_5024 : ∀ n : ℕ, (σ ^ (n + 1)) x = (σ ^ n) (σ x) := fun n => by
    rw [pow_succ, AlgEquiv.mul_apply]
  have hper : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · have hm : StrictMono fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictMono_nat_of_lt_succ fun n => by
      simp only [aux_sym_5024]
      exact (iff_of_alg_hom_lem_31 O _ (aux_sym_5406 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this
  · have hm : StrictAnti fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictAnti_nat_of_succ_lt fun n => by
      simp only [aux_sym_5024]
      exact (iff_of_alg_hom_lem_31 O _ (aux_sym_5406 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this

end aux_sym_5167.AuxNs5216.AuxNs6169
