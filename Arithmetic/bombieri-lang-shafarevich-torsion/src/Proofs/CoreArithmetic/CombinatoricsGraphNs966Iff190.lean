import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem val_iff_lem_190 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) ≤ O.valuation (τ b) ↔ O.valuation a ≤ O.valuation b := by
  have h1 : ∀ c d : E, d ≠ 0 → (O.valuation c ≤ O.valuation d ↔ c / d ∈ O) := fun c d hd => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hd)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hb' : τ b ≠ 0 := by simpa using hb
    rw [h1 _ _ hb', h1 _ _ hb, ← map_div₀, hτ]

private theorem val_iff_lem_370 (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) < O.valuation (τ b) ↔ O.valuation a < O.valuation b := by
  rw [← not_le, ← not_le, val_iff_lem_190 O τ hτ]

theorem val_eq_lem_26 [FiniteDimensional K E] (O : ValuationSubring E) (σ : E ≃ₐ[K] E)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) (x : E) : O.valuation (σ x) = O.valuation x := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, ∀ y, (σ ^ n) y ∈ O ↔ y ∈ O := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ]
  have core_arithmetic_exists_lem_630 : ∀ n : ℕ, (σ ^ (n + 1)) x = (σ ^ n) (σ x) := fun n => by
    rw [pow_succ, AlgEquiv.mul_apply]
  have hper : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · have hm : StrictMono fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictMono_nat_of_lt_succ fun n => by
      simp only [core_arithmetic_exists_lem_630]
      exact (val_iff_lem_370 O _ (deriv_coeff_nat_deg_le_lem_6 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this
  · have hm : StrictAnti fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictAnti_nat_of_succ_lt fun n => by
      simp only [core_arithmetic_exists_lem_630]
      exact (val_iff_lem_370 O _ (deriv_coeff_nat_deg_le_lem_6 n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this

end Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966
