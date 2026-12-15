module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart14
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart45
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1748

theorem core_arithmetic_le_of_zmod_lem_10 (w : CombinatoricsGraphNs232 L) {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Γ : Type} [Fintype Γ]
    (f : convexMeasureDef_696 w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := log_card_sum_le_lem_82 hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem card_eq_lem_112 (w : CombinatoricsGraphNs232 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem artin_galois_le_lem_3774 (sc : CoreArithmeticNs3364) : sc.τ ≤ 1 := by
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.tot_deg_le_lem_36]
  exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end ArtinGaloisNs1748

open ArtinGaloisNs1748

theorem artin_galois_prop_of_log_card_lem_20 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.PolynomialRingsNs1196 sc M a) (J' : w.PolynomialRingsNs1196 sc M₀ a) (hc : w.artinGaloisDef_1328 ≤ sc.T) (hM : M₀ ≤ M)
    {X : towerBound → convexMeasureDef_696 w.D M} {X' : towerBound → convexMeasureDef_696 w.D M₀} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') {ρ : ℝ}
    (hρ : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X o ≠ w.artinGaloisDef_1058 1 X' o) ≤ ρ) (h_step_hyp_59096 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X)) ≤
      tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J' X') (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * coreArithmeticDef_620 ρ sc.T * (norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) + norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X')) := by
  have hτ1 := artin_galois_le_lem_3774 sc
  have val_fld_5684 : ∀ τ : L ≃ₐ[ℚ] L, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 τ X o ≠ w.artinGaloisDef_1058 τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ?_) (hρ.trans (by linarith [sc.core_arithmetic_lt_lem_244]))
    intro h'
    exact h (by rw [CombinatoricsGraphNs232.artin_galois_eq_lem_4820 w τ X o, CombinatoricsGraphNs232.artin_galois_eq_lem_4820 w τ X' o, h'])
  have hdist : dist (w.mvpoly_poly_matrix_eq_lem_62 J X) (w.mvpoly_poly_matrix_eq_lem_62 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (sum_le_lem_206 _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ h_step_hyp_22570 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_118 w (J τ) hc (J' τ) hX hX' (val_fld_5684 τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.artinGaloisDef_1058 1 X) := (w.card_eq_lem_284 1 hX.1).comp f
  have hL' : Loc (f ∘ w.artinGaloisDef_1058 1 X') := (w.card_eq_lem_284 1 hX'.1).comp f
  have hF : dist (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X)) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) ≤ 2 * coreArithmeticDef_620 ρ sc.T :=
    AnalyticZeroFree.convex_measure_le_of_log_card_lem_4 w.W hL hL'
      (le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have h_le_hyp_14472 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 hL']
    exact Real.sqrt_le_sqrt ((AnalyticZeroFree.log_card_sum_le_lem_20 hL').trans hf)
  have hA := abs_le_lem_896 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X)) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X'))
  have hB := abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) (w.mvpoly_poly_matrix_eq_lem_62 J X) (w.mvpoly_poly_matrix_eq_lem_62 J' X')
  rw [convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (w.mvpoly_poly_matrix_eq_lem_62 J X), convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 _ _) (w.mvpoly_poly_matrix_eq_lem_62 J' X')] at hB
  have he : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have matrix_eq_lem_2288 : 0 ≤ coreArithmeticDef_620 ρ sc.T := Real.sqrt_nonneg _
  have h_step_hyp_53576 : norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) * dist (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X)) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) ≤
      norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) * (2 * coreArithmeticDef_620 ρ sc.T) := mul_le_mul_of_nonneg_left hF (convex_measure_eq_zero_lem_728 _)
  have h_step_hyp_24618 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ w.artinGaloisDef_1058 1 X')) * dist (w.mvpoly_poly_matrix_eq_lem_62 J X) (w.mvpoly_poly_matrix_eq_lem_62 J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul h_le_hyp_14472 hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ coreArithmeticDef_620 ρ sc.T * norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X') := mul_nonneg matrix_eq_lem_2288 (convex_measure_eq_zero_lem_728 _)
  rw [← card_eq_lem_112 w]
  nlinarith

end AnalyticZeroFree.Field.Quantitative
