import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq
import Proofs.ConvexMeasure.GFiniteConvexMeasureMemPart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 primeZmodDef_40)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : primeZmodDef_40 p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_19800 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.MatrixLinearNs1586 dep → M) :
    G.matrix_linear_exists_lem dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.matrix_linear_exists_lem]

omit [Fintype ι] [NeZero p] in
private theorem matrix_zmod_eq_lem_30 : Matrix.of (zmodDef_304 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, zmodDef_304, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ} {E : G.MatrixLinearNs1586 dep → towerBound → ZMod (p ^ n)}
  (hξ : MatrixSumZmodStruct8 ζ ξ κ) (hE : MatrixLinearNs1134 fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem core_arithmetic_eq_lem_660 (s t : G.WittSubspaceNs122 dep → ℝ≥0) (c : ℝ) :
    matrixDef_172 ξ E (zmodDef_304 dep p) σ ⟨0, s, t, c⟩ = G.primeZmodDef_38 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [matrixDef_172, G.primeZmodDef_38, core_arithmetic_eq_lem_19800, matrix_zmod_eq_lem_30, hξ.base E _ hE]

private theorem core_arithmetic_prop_lem_382 (hB : Nonempty (G.WittSubspaceNs122 dep)) (s : CoreArithmeticNs3364) :
    (G.CoreArithmeticNs3364.M dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.ConvexMeasureFiniteNs.convex_measure_le_lem_3488 s _ hB S, G.ConvexMeasureFiniteNs.convex_measure_le_lem_3488 s _ hB S]
  simp only [G.CoreArithmeticNs3364.coreArithmeticDef_504, G.CoreArithmeticNs3364.convex_measure_eq_lem_7024, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, core_arithmetic_eq_lem_660 hξ hE]

private theorem core_arithmetic_prop_lem_2222 (hB : Nonempty (G.WittSubspaceNs122 dep)) (s : CoreArithmeticNs3364) :
    (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → WittSubspaceNs46 p)).eval (matrixDef_172 ξ E (zmodDef_304 dep p) σ) =
      (G.CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (G.primeZmodDef_38 ζ E σ) := by
  rw [G.CoreArithmeticNs3364.CoreArithmeticNs16, G.CoreArithmeticNs3364.CoreArithmeticNs16, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, core_arithmetic_prop_lem_382 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010, List.forall_mem_map, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2, G.CoreArithmeticNs3364.convex_measure_eq_lem_7024, core_arithmetic_eq_lem_660 hξ hE]
end Zero

theorem core_arithmetic_mem_lem_918 : PrimeZmodStruct4 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.WittSubspaceNs122 dep => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T then (1 : ℝ≥0) else 0) = polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [polynomial_rings_prop_of_mvpoly_poly_lem_412, InjSurjStruct, G.WittSubspaceNs122.core_arithmetic_mem_lem_6, h]
  have scale : ((G.absDef dep T : ℝ) * s.A - θ * s.N) * σ = ((InjSurjStruct dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.ConvexMeasureFiniteNs.card_le_lem_1030, hA, hN]
    ring
  simp only [G.CoreArithmeticNs3364.S, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8768, ArtinGaloisJoinNs.core_arithmetic_eq_lem_4156, ArtinGaloisJoinNs.core_arithmetic_eq_lem_8836, core_arithmetic_prop_lem_382 hC.IsAbsExistsPred204 d.deriv_norm_eventually_lem σ hB s,
    core_arithmetic_prop_lem_2222 hC.IsAbsExistsPred204 d.deriv_norm_eventually_lem σ hB s, G.convex_measure_eq_lem_5864.zmod_eq_lem_286 d hB hA, G.convex_measure_eq_lem_5864.measurable_abs_zmod_exists_lem d hB hA hN hΔ]
  simp only [zmodDef_340, matrixDef_172, G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem, weight, scale]

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
