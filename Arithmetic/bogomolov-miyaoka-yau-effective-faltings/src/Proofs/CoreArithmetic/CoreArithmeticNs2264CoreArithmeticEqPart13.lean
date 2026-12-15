import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_8018 : IsMatrixLinearEqPred2038 := by
  intro hA hPa hLP h_le_hyp_1704 hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, sumDef_530⟩ := hC L Ω t hb C.N b d₀ hs.mvpolyPolyDerivDef_50.1 hs.mvpolyPolyDerivDef_50.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).deriv_norm_eventually_lem C.N b).1
  have polynomial_rings_lt_lem_158 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, matrix_linear_eq_zero_lem_502] at hwu
    exact hu.ne hwu
  have abelianHeightsDef_260 : b.1 w < 1 := (log_iff_lem_10 ((Valuation.ne_zero_iff _).2 polynomial_rings_lt_lem_158)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.CoreArithmeticNs3170 b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : sumDef_80 C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.mvpolyPolyDerivDef_50.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (sumDef_530 c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (h_le_hyp_1704 L Ω t hb b _ w (fun c => ⟨0, by simp [hs.mvpolyPolyDerivDef_50.2]⟩) polynomial_rings_lt_lem_158 abelianHeightsDef_260
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show sumDef_80 C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (h_le_hyp_1704 L Ω t hb b _ w (fun c => by
      simpa [hs.mvpolyPolyDerivDef_50.2] using (hs.core_arithmetic_prop_lem_170 i).2 c) polynomial_rings_lt_lem_158 abelianHeightsDef_260 (by simp [d0])).1)

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
