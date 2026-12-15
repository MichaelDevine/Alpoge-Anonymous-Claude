import Proofs.CoreArithmetic.PolynomialRingsNs966PolynomialRingsNs54
import Proofs.CoreArithmetic.EffectiveFormCoreArithmeticEqPart13
import Proofs.CombinatoricsGraph.HeightTransferSpecialise
import Proofs.PolynomialRings.HeightTransferArtinGalois3028
import Proofs.ArtinGalois.HeightTransferArtinGalois3028
import Proofs.CombinatoricsGraph.HeightTransferArtinGalois3028Part2
import Proofs.CombinatoricsGraph.HeightTransferArtinGalois3028
import Proofs.CoreArithmetic.MatrixLinearNs2526CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs2526FractionsPrime250
import Proofs.CoreArithmetic.CoreArithmeticNs144DerivEqMvpoly
import Proofs.CombinatoricsGraph.CoreArithmeticNs144CoeffLe42
import Proofs.CombinatoricsGraph.CoreArithmeticNs144LemmasCoeffLt4
import Proofs.SchemesCurves.CoreArithmeticNs144SchemesCurvesEq
import Proofs.ArtinGalois.CoreArithmeticNs144ArtinGalois418
import Proofs.ArtinGalois.FieldAbsLe1902
import Proofs.ArtinGalois.FieldMvpolyPolyIdeal
import Proofs.PolynomialRings.FieldMatrixDetDeriv
import Proofs.WittSubspace.WittSubspaceNs1084PrimeSpectrumFin
import Proofs.PolynomialRings.PolynomialRingsNs858CoreArithmetic2590
import Proofs.ArtinGalois.CoreArithmeticNs2554ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsComapNsComapPolynomialRings422
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsExists
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolySupp
import Proofs.PolynomialRings.DivisorialModelsArtinGalois1596
import Proofs.PolynomialRings.DivisorialModelsCoreArithmetic32
import Proofs.PolynomialRings.DivisorialModelsCoeffIffMvpoly
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyEq
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsNs1616
import Proofs.PolynomialRings.DivisorialModelsPolynomialRings76
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsEqPart2
import Proofs.PolynomialRings.DivisorialModelsPolynomialRingsEqPart3
import Proofs.MatrixLinear.DivisorialModelsMatrixLinearEq
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyNe
import Proofs.PolynomialRings.DivisorialModelsMvpolyPolyNePart2
import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMem
import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMemPart2

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.DivisorialModels

theorem witt_subspace_prop_of_witt_mvpoly_lem_78 {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134) : PolynomialRingsNs54 (jump G) := by
  have h₁ := h₀.jump
  have l := PolynomialRingsNs858.core_arithmetic_prop_lem_2590
  have lb := polynomial_rings_eq_lem_6558 (CoreArithmeticNs144.nat_deg_abs_exists_lem_4 CoreArithmeticNs144.core_arithmetic_eq_lem_23980 CoreArithmeticNs144.val_eq_lem_372 CoreArithmeticNs144.IsNormExistsPred96)
    CoreArithmeticNs144.schemes_curves_eq_lem_698
  have un := polynomial_rings_eq_lem_3114 polynomial_rings_eq_lem_6174 polynomial_rings_eq_lem_2732 MatrixLinearCompleteNs lb inj_eq_lem_232
  have polynomial_rings_exists_of_coeff_lem_6 := l.pole (l.finite MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32 l.place)
  have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => HeightTransfer.combinatorics_graph_eq_lem_5880 _ _ h
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => HeightTransfer.polynomial_rings_eq_lem_4346 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have polynomial_rings_eq_lem := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => HeightTransfer.artin_galois_eq_lem_380 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have fa := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => HeightTransfer.combinatorics_graph_eq_lem_1848 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have al := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => l.core_arithmetic_prop_lem_1492 polynomial_rings_exists_of_coeff_lem_6 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (ce.at h₀ 1) (polynomial_rings_eq_lem.at h₀ 1)
  have sum_eq_lem_636 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => l.simple _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have mvpolyPolyDef_182 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => Field.artin_galois_eq_lem_7284 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have re := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => polynomial_rings_eq_lem_4464 polynomial_rings_eq_lem_6174 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have ge := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    polynomial_rings_eq_lem_5026 polynomial_rings_eq_lem_6174 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (mvpolyPolyDef_182.at h₀ 1)
  have polynomialRingsDef_692 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => polynomial_rings_eq_lem_5062 polynomial_rings_eq_lem_6174 polynomial_rings_eq_lem_4522 polynomial_rings_eq_lem_2732 MatrixLinearCompleteNs
    core_arithmetic_eq_lem_18366 polynomial_rings_eq_lem_5880 un polynomial_rings_eq_lem_6784 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (ge.at h₀ 2)
  have st := h₀.core_arithmetic_eq_lem_22326 3 fun _ h =>
    polynomial_rings_eq_lem_1324 polynomial_rings_eq_lem_4522 matrix_linear_eq_lem_7576 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 3) (re.at h₀ 3) (polynomialRingsDef_692.at h₀ 3)
  exact ⟨h₁, MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32, MatrixLinearNs2526.mvpoly_poly_eq_lem_608, MatrixLinearNs2526.artin_galois_eq_lem_1400,
    CompleteVarieties.CoreArithmeticNs2554.artin_galois_eq_lem_4026 MatrixLinearNs2526.mvpoly_poly_inj_eq_lem_32 l.place CompleteVarieties.CoreArithmeticNs2554.polynomial_rings_eq_lem_1748,
    polynomial_rings_eq_lem_5880, lb, matrix_linear_eq_lem_7576, polynomial_rings_eq_lem_4522, inj_eq_lem_232, Field.mvpoly_poly_prime_eq_lem,
    Field.polynomial_rings_eq_lem_4634, WittSubspaceNs1084.log_eq_lem_46, witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀, ce.next h₀,
    h₀.core_arithmetic_eq_lem_1572 fun _ h => PolynomialRingsNs10.artin_galois_eq_lem_1552 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0).1 (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0).2.2.2.1,
    ge.next h₀, re.next h₀, st.next h₀,
    h₁.core_arithmetic_eq_lem_1572 fun _ h => HeightTransfer.combinatorics_graph_eq_lem_2596 CoreArithmeticNs144.core_arithmetic_eq_lem_23980 CoreArithmeticNs144.val_eq_lem_372 CoreArithmeticNs144.IsNormExistsPred96 _ _ h
      ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((convexMeasureDef_652.next h₀).at h₁ 0) ((polynomial_rings_eq_lem.next h₀).at h₁ 0),
    h₁.core_arithmetic_eq_lem_1572 fun _ h => l.model _ _ h ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((sum_eq_lem_636.next h₀).at h₁ 0)⟩

theorem polynomial_rings_eq_lem_6386 (p : PolynomialRingsNs966.WittSubspaceNs1034) (s : CoreArithmeticNs908) (sums : MatrixLinearNs110.FinPlaceInjStruct4) (convex_measure_eq_lem_1400 : Curves.InjAbsStruct6)
    (lower : Curves.FinrankInjAbsStruct) (forms : InjValStruct) {G₀ G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G) (h_le_hyp_12506 : ∀ b, G₀ b ≤ G b) :
    (DivisorialModels.IsMvpolyPolyLogHeightLePred6 G₀ → CoreArithmeticNs3494 (jump^[11] G) (WittSubspaceNs38 IsArtinGaloisLePred120)) ∧
      (IsLogEqPred2 G₀ → CoreArithmeticNs3494 (jump^[11] G) (WittSubspaceNs38 fun d _ => DiscrFinrankLogStruct16 d)) := by
  have t := witt_subspace_prop_of_witt_mvpoly_lem_78 (h₀.abs_le_lem_2052 3) fun _ h => core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩
  have le := fun b => ((h_le_hyp_12506 b).trans (h₀.core_arithmetic_le_lem_2706 0 3 b)).trans ((h₀.abs_le_lem_2052 3).core_arithmetic_le_lem_3312 b)
  have h_step_hyp_19636 : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[11] G = f (f (f (f (f (f (f (f (f^[3] G)))))))) := fun _ => rfl
  rw [h_step_hyp_19636]
  generalize jump (jump^[3] G) = H at t le
  have h₄ := t.good
  have h₈ := h₄.jump.jump.jump.jump
  have up := fun b => (((h₄.core_arithmetic_le_lem_3312 b).trans (h₄.jump.core_arithmetic_le_lem_3312 b)).trans (h₄.jump.jump.core_arithmetic_le_lem_3312 b)).trans
    (h₄.jump.jump.jump.core_arithmetic_le_lem_3312 b)
  have core_arithmetic_eq_lem_16174 := core_arithmetic_eq_lem_15626 t p sums h₈ (fun b => (le b).trans (up b)) up (core_arithmetic_prop_lem_624 t p forms)
  exact ⟨fun v => core_arithmetic_prop_lem_3744 s convex_measure_eq_lem_1400 lower h₈.jump.jump (core_arithmetic_eq_lem_16174.1 v),
    fun v _ h => core_arithmetic_eq_lem_16174.2 v _ fun b => (h₈.jump.jump.core_arithmetic_le_lem_926 (by norm_num) b).trans (h b)⟩

end Arithmetic2.MilnorWood.PolynomialRingsNs966
