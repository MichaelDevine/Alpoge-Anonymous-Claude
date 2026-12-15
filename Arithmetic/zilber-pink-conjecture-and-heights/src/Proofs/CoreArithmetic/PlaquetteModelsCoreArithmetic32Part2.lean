module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraphEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section


theorem core_arithmetic_prop_lem_32 {𝓛 : CoreArithmeticNs1872} {P : CoreArithmeticStruct58} {k nR matrix_linear_mem_lem_2576 G q₀ u x : ℕ} {convexMeasureDef_660 : Bool → ℕ}
    {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
    {f : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494} (h : CombinatoricsGraphNs2 P k P.σ nR matrix_linear_mem_lem_2576 G q₀ u convexMeasureDef_660 E
      fun w : 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1) =>
        f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : convexMeasureDef_660 false ≤ card 𝓛.coreArithmeticDef_770) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T)
    (h3 : matrix_linear_mem_lem_2576 ≤ G * (𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
      (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1)) *
        (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T) :
    ∃ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ y, WittSubspaceNs1200 0 P.i₀ (L y)) →
      ∑ y, norm_integral_eq_of_measurable_lem P.MatrixLinearNs718.D (L y) ≤ 2 ^ P.c →
      TensorLiouvilleNs68 (2 * k / 2 ^ P.MatrixLinearNs718.s) (abs_le_lem_984 P.MatrixLinearNs718.H P.i₀ (∑ y, L y * f y))
        (abs_le_lem_984 P.MatrixLinearNs718.H (P.i₀ + k)
          (∑ y, L y * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 y))) := by
  obtain ⟨R, coreArithmeticDef_830, _, _, convexMeasureDef_462, V, hR, h_le_hyp_3060, h_eq_hyp_5220, hS⟩ := h
  have hT : 1000000 ≤ 𝓛.T := le_trans (by norm_num) h5
  set A := 𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1) with hA
  set q := q₀ + 10 * 𝓛.T with hq
  obtain ⟨hA1, hV, h_le_hyp_8298⟩ := CoreArithmeticNs3426.combinatorics_graph_le_lem_16 hA.symm
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := CoreArithmeticNs3426.combinatorics_graph_le_lem_886 hA1 (by omega) (h7.trans h_dvd_hyp_98)
  have artinGaloisDef_324 : card (BitHypercube 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  obtain ⟨mvpolyPolyDef_574, c0, c1⟩ := CoreArithmeticNs3426.core_arithmetic_eq_zero_lem_1052 (coreArithmeticDef_830 := coreArithmeticDef_830) (CombinatoricsGraphNs618 := Fin (2 * 𝓛.T)) (by simp; omega)
  obtain ⟨artin_galois_le_lem_820, tg, hF, hc, hw⟩ := hS false _ _ _ (CoreArithmeticNs3426.coreArithmeticDef_2254 (CoreArithmeticNs3426.combinatoricsGraphDef_204 𝓛)) mvpolyPolyDef_574 _ q _
    (CoreArithmeticNs3426.abs_exists_lem_458 _) c0 h1 h_le_hyp_8298 (by simp; omega)
    ((Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (by omega))).trans a1) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BitHypercube 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by rw [artinGaloisDef_324]; omega)
  obtain ⟨sum_exists_of_abs_lem, h_step_hyp_7150, matrix_eq_lem_224⟩ := CoreArithmeticNs3426.combinatorics_graph_prop_of_abs_lem_10
    (ArtinGaloisNs636 := fun κ => (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 fun r => κ (e r))
    c0 c1 (hF.core_arithmetic_eq_lem_22754 fun r => e r) (fun κ hκ => hw _ (.inr hκ.2))
    (fun κ hκ => Nat.le_of_mul_le_mul_left ((hc _ hκ.2).trans h3) hG) hV a1 (by simp; omega) h4
  have ha : 50 * (card (BitHypercube 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1) * (2 * 𝓛.T + 1 + 1) ≤
      150 * (A * 2 ^ 𝓛.T * q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 50
      (by rw [artinGaloisDef_324]; omega : card (BitHypercube 𝓛.T × Fin 𝓛.k₀) + 2 * k + 1 ≤ 2 * (A * 2 ^ 𝓛.T)))
      (by omega : 2 * 𝓛.T + 1 + 1 ≤ q)
    nlinarith
  refine ⟨⟨_, fun κ => sum_exists_of_abs_lem (Function.uncurry κ), fun κ hκ => (h_step_hyp_7150 _ hκ).1,
    (matrix_eq_lem_224.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticNs2252.IsMatrixLinearPropPred e (w := 2 * 𝓛.T + 1) P.σ hR.1 (by rw [artinGaloisDef_324, pow_succ]; omega))).le
      ((CoreArithmeticNs3426.combinatorics_graph_le_lem_1784 (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (by omega) ha
        (hV.core_arithmetic_le_lem_6808 (by omega))).trans ?_) fun _ => rfl⟩, fun L hL hL2 => ?_⟩
  · exact (Nat.mul_right_comm _ _ _).trans_le (Nat.mul_le_mul_right _ h7)
  convert CoreArithmeticNs3426.combinatorics_graph_prop_of_sum_lem_40 hR hQ e L hL hL2 using 4 with y
  refine (Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun κ => ?_).symm
  simp only [Equiv.curry_apply, Function.uncurry_curry, propIndicator]
  split_ifs with hκ
  · rw [(h_step_hyp_7150 κ hκ).2]
  · simp

end
end PlacedTensorLiouville.PlaquetteModels
