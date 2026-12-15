module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def IsArtinGaloisExistsPred432 (w : CombinatoricsGraphNs232 L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → convexMeasureDef_696 w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z h.choose) else 0

theorem IsIdealCardAbsExistsPred : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    (∀ γ, MatrixLinearNs1134 (IsArtinGaloisPropPred70 w X pos W γ)) ∧ (∀ γ, MatrixLinearNs1134 (X γ)) ∧
      (∀ γ, card_abs_prod_le_lem (fun t => w.artinGaloisDef_1058 1 (IsArtinGaloisPropPred70 w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 (X γ) t + IsArtinGaloisExistsPred432 w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      MatrixLinearNs370.ConvexMeasureConeNs2 (fun o γ => X γ o) (Λ.IsConvexMeasureExistsPred2 X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG => ?_⟩
  have h_le_hyp_4652 := convex_measure_iff_lem_102.1 hG.val_fld_4476
  have hXs : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.1 h_le_hyp_4652.1).1
  have hWs : ∀ α, MatrixLinearNs1134 (W α) := (convex_measure_iff_lem_316.1 h_le_hyp_4652.2.1).1
  have h_step_hyp_18170 : ∀ γ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X γ) (W α)) := fun γ α =>
    convex_measure_iff_lem_102.2 ⟨hXs γ, hWs α, h_le_hyp_4652.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have h_coeff_eq_hyp_48 : ∀ γ, MatrixLinearNs1134 (IsArtinGaloisPropPred70 w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := convex_measure_eq_lem_2696 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (h_step_hyp_18170 γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [IsArtinGaloisPropPred70, dif_pos h] using hl
    · simpa only [IsArtinGaloisPropPred70, dif_neg h] using hXs γ
  have hpr : ∀ γ, card_abs_prod_le_lem (fun t => w.artinGaloisDef_1058 1 (IsArtinGaloisPropPred70 w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.artinGaloisDef_1058 1 (X γ) t + IsArtinGaloisExistsPred432 w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := ArtinGaloisNs2788.card_ne_lem_22 w (h_step_hyp_18170 γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < AlgebraicNumbers γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (AlgebraicNumbers γ))
      refine le_trans (le_of_eq (CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => ?_)) (hb.trans ?_)
      · simp only [IsArtinGaloisPropPred70, IsArtinGaloisExistsPred432, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [CombinatoricsGraphNs104.convex_measure_eq_zero_lem_50]
      · linarith [sc.core_arithmetic_lt_lem_244]
      · intro o
        simp only [IsArtinGaloisPropPred70, IsArtinGaloisExistsPred432, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : MatrixLinearNs370.ConvexMeasureConeNs2 (fun o γ => X γ o) (Λ.IsConvexMeasureExistsPred2 X) := by
    intro g hg
    show g • core_arithmetic_prop_lem_1546 Finset.univ (fun γ => Λ.part γ (X γ)) = core_arithmetic_prop_lem_1546 Finset.univ (fun γ => Λ.part γ (X γ))
    rw [abs_eq_lem_178]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨h_coeff_eq_hyp_48, hXs, hpr, hfix⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
