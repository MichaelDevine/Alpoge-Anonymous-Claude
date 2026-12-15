module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraphEq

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

theorem core_arithmetic_prop_lem_32 {𝓛 : CoreArithmeticNs1872} {P : CoreArithmeticStruct58} {k nR matrix_linear_mem_lem_2576 G q₀ u x : ℕ} {convexMeasureDef_660 : Bool → ℕ} {E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494}
    {f : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494} (h : CombinatoricsGraphNs2 P k P.σ nR matrix_linear_mem_lem_2576 G q₀ u convexMeasureDef_660 E
      fun w : 𝓛.CoreArithmeticNs226 × BitHypercube 𝓛.T' → ArtinGaloisJoinNs (𝓛.l + 1) => f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2)
    (hQ : 1 ≤ P.Q) (h1 : convexMeasureDef_660 false ≤ card 𝓛.coreArithmeticDef_770) (h2 : nR ≤ 𝓛.k₀ * 2 ^ 𝓛.T) (h3 : matrix_linear_mem_lem_2576 ≤ G * (𝓛.ArtinGaloisNs2632 * 2 ^ 𝓛.T))
    (hG : 0 < G) (h4 : card 𝓛.PolynomialRingsNs1906 ≤ 2 ^ 𝓛.T) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T) (core_arithmetic_eq_lem_23628 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 + (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1)) *
      (q₀ + 10 * 𝓛.T) ^ 1030 ≤ x) (h_dvd_hyp_98 : x ≤ 2 ^ 𝓛.T) :
    ∃ CoreArithmeticInjNs2 : CoreArithmeticNs204 𝓛 x, ∀ L : (BitHypercube 𝓛.T → 𝓛.CoreArithmeticNs226 → F) → ConvexMeasureNs1494, (∀ y, WittSubspaceNs1200 0 P.i₀ (L y)) → ∑ y, norm_integral_eq_of_measurable_lem P.MatrixLinearNs718.D (L y) ≤ 2 ^ P.c →
      TensorLiouvilleNs68 (2 * k / 2 ^ P.MatrixLinearNs718.s) (abs_le_lem_984 P.MatrixLinearNs718.H P.i₀ (∑ y, L y * f y))
        (abs_le_lem_984 P.MatrixLinearNs718.H (P.i₀ + k) (∑ y, L y * ∑ κ, propIndicator (CoreArithmeticInjNs2.good κ) * (CoreArithmeticInjNs2.sum_exists_of_abs_lem κ).val E (𝓛.coreArithmeticDef_1086 y))) := by
  obtain ⟨R, coreArithmeticDef_830, _, _, convexMeasureDef_462, V, h_step_hyp_40020, hR, h_step_hyp_8726, hS⟩ := h
  generalize hA : 𝓛.k₀ + k + 𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860 +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.IsMatrixLinearExistsPred280 * (u + card 𝓛.CoreArithmeticNs428 + card 𝓛.PolynomialRingsNs1906) + 1) = A at h7
  generalize hq : q₀ + 10 * 𝓛.T = q at h7
  obtain ⟨hA1, hV, hu⟩ := CoreArithmeticNs3426.combinatorics_graph_le_lem_16 hA
  obtain ⟨h_dvd_hyp_224, hN, norm_le_lem_540, hk⟩ := CoreArithmeticNs3426.combinatorics_graph_le_lem_886 hA1 (by omega) (h7.trans h_dvd_hyp_98)
  have hx : A * 2 ^ 𝓛.T * q ^ 1030 ≤ x * 2 ^ 𝓛.T := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ h7
  clear h7 hA
  obtain ⟨mvpolyPolyDef_574, c0, c1⟩ := CoreArithmeticNs3426.core_arithmetic_eq_zero_lem_1052 (coreArithmeticDef_830 := coreArithmeticDef_830) (CombinatoricsGraphNs618 := Fin (2 * 𝓛.T)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨artin_galois_le_lem_820, tg, hF, hc, hw⟩ := hS false 𝓛.coreArithmeticDef_770 _ _ (CoreArithmeticNs3426.coreArithmeticDef_2254 (CoreArithmeticNs3426.combinatoricsGraphDef_204 𝓛)) mvpolyPolyDef_574 (A * 2 ^ 𝓛.T) q (2 * 𝓛.T + 1)
    (CoreArithmeticNs3426.abs_exists_lem_458 _) c0 h1 hu (by simp; omega) (by rw [pow_succ]; omega) (by omega)
  obtain ⟨e⟩ : Nonempty (R ↪ BitHypercube 𝓛.T × Fin 𝓛.k₀) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hR.trans h2)
  let ArtinGaloisNs636 := fun κ : BitHypercube 𝓛.T × Fin 𝓛.k₀ → F =>
    (∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ CoreArithmeticNs214.CoreArithmeticNs3170 P.σ convexMeasureDef_462 fun r => κ (e r)
  obtain ⟨sum_exists_of_abs_lem, p1, p2⟩ := CoreArithmeticNs3426.combinatorics_graph_prop_of_abs_lem_10 (ArtinGaloisNs636 := ArtinGaloisNs636) (v := fun κ => V fun r => κ (e r)) (q := q) c0 c1 (hF.core_arithmetic_eq_lem_22754 e)
    (fun κ g => hw _ (.inr g.2)) (fun κ g => Nat.le_of_mul_le_mul_left ((hc _ g.2).trans h3) hG) hV h_dvd_hyp_224
    (by rw [Fintype.card_fin]; omega) h4
  have IsTensorLiouvilleLePred : card (BitHypercube 𝓛.T × Fin 𝓛.k₀) = 𝓛.k₀ * 2 ^ 𝓛.T := by simp [mul_comm]
  have core_arithmetic_ne_zero_lem_70 := p2.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticNs2252.IsMatrixLinearPropPred e (w := 2 * 𝓛.T + 1) P.σ h_step_hyp_40020.1 (by rw [IsTensorLiouvilleLePred, pow_succ]; omega))
  refine ⟨⟨fun κ => ArtinGaloisNs636 fun p => κ p.1 p.2, fun κ => sum_exists_of_abs_lem fun p => κ p.1 p.2, fun κ g => (p1 _ g).1,
    core_arithmetic_ne_zero_lem_70.le ?_ fun _ => rfl⟩, fun L l1 sqrtNormIntegralDef => ?_⟩
  · refine (CoreArithmeticNs3426.combinatorics_graph_le_lem_1784 (by omega) (by omega) ?_ (hV.core_arithmetic_le_lem_6808 (by omega))).trans hx
    rw [IsTensorLiouvilleLePred, mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (show _ ≤ 3 * (A * 2 ^ 𝓛.T) by omega)
      (show _ ≤ q by omega))).trans_eq (by ring)
  · convert CoreArithmeticNs3426.combinatorics_graph_prop_of_sum_lem_40 h_step_hyp_40020 hQ e L l1 sqrtNormIntegralDef using 4 with y
    refine (Fintype.sum_equiv (Equiv.curry _ _ F) _ _ fun κ => ?_).symm
    change _ = propIndicator (ArtinGaloisNs636 κ) * (sum_exists_of_abs_lem κ).val E _
    by_cases g : ArtinGaloisNs636 κ
    · rw [(p1 κ g).2]
    · rw [core_arithmetic_eq_zero_lem_742 g, zero_mul, zero_mul]

end
end PlacedTensorLiouville.PlaquetteModels
