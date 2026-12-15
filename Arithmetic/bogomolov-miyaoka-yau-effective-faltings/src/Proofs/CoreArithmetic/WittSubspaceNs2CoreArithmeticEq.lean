import Proofs.MatrixLinear.WittSubspaceNs2MatrixLinearPred22

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_21576 : IsMatrixLinearEqPred1736 := by
  intro T K _ _ _ X s b hb v β N core_arithmetic_eq_lem_15176 hN c ρ hρ μ hμ
  have h1 : ∀ a, μ (algebraMap ArtinGaloisStruct462 K a) = β a := fun a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly ArtinGaloisStruct462 β c ρ hρ).const] at this
    exact_mod_cast this
  have key : ∀ (w : ℕ) (e u : K), v N.factorial ^ (N ^ 2 * w) * (μ (e * (X.D u / u) ^ w) * ρ ^ w) ≤ μ e := fun w e u => by
    have h2 : (β (N.factorial : ArtinGaloisStruct462) : ℝ) ^ N ^ 2 * μ (X.D u / u) * ρ ≤ 1 := by
      rw [map_div₀, NNReal.coe_div, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_one_of_le₀ (T.core_arithmetic_prop_of_prime_lem_8 ArtinGaloisStruct462 K X s b hb β N hN c ρ hρ μ hμ u) (NNReal.coe_nonneg _)
    have h3 := mul_le_of_le_one_right (μ e).coe_nonneg (pow_le_one₀ (n := w) (by positivity) h2)
    rw [core_arithmetic_eq_lem_15176, map_mul, map_pow, pow_mul]
    push_cast
    exact le_of_eq_of_le (by ring) h3
  refine ⟨fun a => ?_, h1, fun w φ => ⟨?_, ?_⟩⟩
  · rw [Valuation.mem_valuationSubring_iff, h1, core_arithmetic_eq_lem_15176]
    exact NNReal.coe_le_coe.symm
  · rintro ⟨e, he, u, rfl⟩
    exact (key w e u).trans (NNReal.coe_le_coe.mpr he)
  · rintro ⟨e, he, u, rfl⟩
    exact (key w e u).trans_lt (NNReal.coe_lt_coe.mpr
      ((Valuation.isEquiv_valuation_valuationSubring μ).lt_one_iff_lt_one.mpr he))

end Arithmetic2.Parshin.WittSubspaceNs2
