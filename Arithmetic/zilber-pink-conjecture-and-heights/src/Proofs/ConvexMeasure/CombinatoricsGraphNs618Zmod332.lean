module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurablePrimeLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.ConvexMeasureNs1702

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}
variable {ι : Type} [Fintype ι]

def zmodDef_332 (S : WittSubspaceNs1120 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0)
    (φ : ℕ → ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ n)) : CurveReduction p W.M :=
  core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) (fun q : ℕ × ι => γ q.1 q.2 • zmodDef_20 S n N' (U q.2) q.1 E₁ E₂) ⊞₂
    ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))

def sumDef_426 (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => ∑ i, γ m i * artinGaloisDef_1432 (U i) μ

def IsMeasurableCardSumEqZeroPred (n : ℕ) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun j μ => φ j μ + ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U γ m μ


private theorem card_prop_of_measurable_lem {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {U U' : Set ℝ} (hU : MeasurableSet U) (hU' : MeasurableSet U') (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (h_subset_hyp_106 : U' ⊆ matrix_linear_eq_lem_80 p) {m m' : ℕ} (hm : m < n) (hm' : m' < n) (coeff_ne_zero_of_val_lem : m ≠ m' ∨ primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U') = 0)
    (s : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N'.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s)
             (zmodDef_164 S n (IsConvexMeasureLtPred24 U' m' (N'.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U' m' (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      tensorLiouvilleDef_126 (zmodDef_20 S n N' U m E₁ E₂) (zmodDef_20 S n N' U' m' E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_hyp_16728
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_mvpoly_poly_eq_hyp_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_hyp_8460 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_hyp_16728, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_3184 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_hyp_8460]; exact inv_anti₀ (by norm_num) h_mvpoly_poly_eq_hyp_2
  have prop_fld_734 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_matrix_eq_hyp_6 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right prop_fld_734]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have hle : ∀ (V : Set ℝ) (j : ℕ), ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 j (artinGaloisDef_1432 V) i μ ≤ IsPrimeZmodLtPred4 (j + 1) (artinGaloisDef_1432 V) i μ := by
    intro V j i μ _
    unfold IsPrimeZmodLtPred4
    split_ifs <;> first | omega | simp
  have h_le_hyp_6578 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU hUI (show m + 1 ≤ n by omega)
  have artin_galois_eq_lem_10008 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU hUI hm.le
  have h_le_hyp_14194 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU' h_subset_hyp_106 (show m' + 1 ≤ n by omega)
  have h_step_hyp_35782 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU' h_subset_hyp_106 hm'.le
  rw [convex_measure_eq_of_zmod_lem_580 S (convex_measure_prop_of_measurable_lem_22 hU hUI hm) (convex_measure_prop_of_measurable_lem_22 hU' h_subset_hyp_106 hm') (convex_measure_prop_of_measurable_lem_66 hU hUI hm prop_fld_734)
    (convex_measure_prop_of_measurable_lem_66 hU' h_subset_hyp_106 hm' prop_fld_734) (fun i μ _ => convex_measure_le_lem_1430 h_matrix_eq_hyp_6 i μ)
    (fun i μ _ => convex_measure_le_lem_1430 h_matrix_eq_hyp_6 i μ) hE s]
  simp only [zmodDef_20]
  rw [convex_measure_le_lem_1476]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_of_zmod_lem_50 N' _ _) (by positivity))
  rw [sum_eq_lem_552 N' _ (matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 (m' + 1) (artinGaloisDef_1432 U')) +
      matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m' (artinGaloisDef_1432 U')))
    (matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m' (artinGaloisDef_1432 U')) + matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 (m' + 1) (artinGaloisDef_1432 U')))
    (fun v _ => convex_measure_eq_of_zmod_lem_580 S h_le_hyp_6578 h_le_hyp_14194 artin_galois_eq_lem_10008 h_step_hyp_35782 (hle U m) (hle U' m') hE v)
    (fun v _ w _ hvw => convex_measure_eq_of_zmod_lem_204 S h_le_hyp_6578 h_le_hyp_14194 artin_galois_eq_lem_10008 h_step_hyp_35782 (hle U m) (hle U' m') hE hvw)]
  simp only [convex_measure_lt_lem_404, convex_measure_lt_lem_10, convex_measure_lt_lem_218, sum_mem_lem_742, convex_measure_mem_lem_300 hUI, convex_measure_mem_lem_300 h_subset_hyp_106]
  rcases coeff_ne_zero_of_val_lem with coeff_ne_zero_of_val_lem | hP
  · have hs : (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then 1 - ε else 0 : ℝ≥0) : ℝ)) +
        (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else if k = m then ε else 0 : ℝ≥0) : ℝ) *
          ((if k < m' then (1 : ℝ≥0) else if k = m' then ε else 0 : ℝ≥0) : ℝ)) =
        (ε : ℝ) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) +
        (1 - ε) * ((∑ k ∈ Finset.range n, ((if k < m + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ)) +
          (∑ k ∈ Finset.range n, ((if k < m then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ) *
            ((if k < m' + 1 then (1 : ℝ≥0) else 0 : ℝ≥0) : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub prop_fld_734, NNReal.coe_one, NNReal.coe_zero]); ring)
    have key : ∀ A B : ℝ, (K : ℝ)⁻¹ * (K : ℝ)⁻¹ * (K * A + K * (K - 1) * B) = (K : ℝ)⁻¹ * A + (1 - (K : ℝ)⁻¹) * B := by
      intro A B
      field_simp
    rw [h_le_hyp_8460] at hs ⊢
    rw [key]
    apply le_of_eq
    linear_combination (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U')) * hs
  · rw [hP]
    simp

private theorem card_zmod_le_of_measurable_lem (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : ConvexMeasureNs1910 n φ) (s : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_164 S n φ φ E₁ E₂ s) (zmodDef_164 S n (IsConvexMeasureLtPred24 U m (N'.card : ℝ≥0)⁻¹) (IsZmodLtPred2 U m (N'.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) (zmodDef_20 S n N' U m E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_hyp_16728
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_mvpoly_poly_eq_hyp_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_hyp_8460 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_hyp_16728, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_3184 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_hyp_8460]; exact inv_anti₀ (by norm_num) h_mvpoly_poly_eq_hyp_2
  have prop_fld_734 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_matrix_eq_hyp_6 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right prop_fld_734]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  have h_le_hyp_6578 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU hUI (show m + 1 ≤ n by omega)
  have artin_galois_eq_lem_10008 := ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 hU hUI hm.le
  have hle : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    unfold IsPrimeZmodLtPred4
    split_ifs <;> first | omega | simp
  refine le_trans (le_of_eq ?_) (card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE _)
  have hsum : ∀ w ∈ N', tensorLiouvilleDef_126 (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))
      (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) =
        matrixMatrixDef_4 p n φ (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n φ (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) := by
    intro w _
    rw [← zmod_eq_lem_828 S hφ hE w]
    exact convex_measure_eq_of_zmod_lem_580 S hφ h_le_hyp_6578 hφ artin_galois_eq_lem_10008 (fun _ _ _ => le_rfl) hle hE w
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hK0.ne',
    convex_measure_eq_of_zmod_lem_580 S hφ (convex_measure_prop_of_measurable_lem_22 hU hUI hm) hφ (convex_measure_prop_of_measurable_lem_66 hU hUI hm prop_fld_734) (fun _ _ _ => le_rfl)
      (fun i μ _ => convex_measure_le_lem_1430 h_matrix_eq_hyp_6 i μ) hE s]
  simp only [convex_measure_lt_lem_404, convex_measure_lt_lem_10, convex_measure_lt_lem_218, sum_mem_lem_208, convex_measure_mem_lem_300 hUI]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | ((try simp only [NNReal.coe_sub prop_fld_734, NNReal.coe_one, NNReal.coe_zero]) <;> ring)

omit [Fact p.Prime] in
private theorem sum_lt_lem_24 (j : ℕ) (τ : ℕ → ℝ≥0) (hτ : n ≤ j → τ j = 0) (c : ℝ≥0) :
    ∑ m ∈ Finset.range n, (if j < m then τ m else if j = m then c * τ m else 0) =
      ∑ m ∈ (Finset.range n).filter (j < ·), τ m + c * τ j := by
  classical
  rw [Finset.sum_ite, Finset.sum_ite_eq]
  congr 1
  by_cases hj : j < n
  · simp [hj]
  · simp [hj, hτ (by omega)]

omit [Fact p.Prime] in
private theorem sum_mem_lem_1960 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) {ε : ℝ≥0} (hε : ε ≤ 1) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • IsConvexMeasureLtPred24 (U q.2) q.1 ε) + φ =
      fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + sumDef_426 U γ m μ - ε * sumDef_426 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → sumDef_426 U γ j μ = 0 := fun h => by simp [sumDef_426, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * IsConvexMeasureLtPred24 (U i) m ε j μ =
      if j < m then sumDef_426 U γ m μ else if j = m then (1 - ε) * sumDef_426 U γ m μ else 0 := by
    intro m
    unfold IsConvexMeasureLtPred24 sumDef_426
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_lt_lem_24 j _ hτ, tsub_mul, one_mul]
  simp only [IsMeasurableCardSumEqZeroPred]
  rw [add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hε)]
  ring

omit [Fact p.Prime] in
private theorem sum_mem_lem_1962 {U : ι → Set ℝ} {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0)
    (φ : ℕ → ℝ → ℝ≥0) (ε : ℝ≥0) :
    (∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 • IsZmodLtPred2 (U q.2) q.1 ε) + φ =
      fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + ε * sumDef_426 U γ m μ := by
  funext j μ
  have hτ : n ≤ j → sumDef_426 U γ j μ = 0 := fun h => by simp [sumDef_426, hγ j h]
  have h1 : ∀ m, ∑ i, γ m i * IsZmodLtPred2 (U i) m ε j μ =
      if j < m then sumDef_426 U γ m μ else if j = m then ε * sumDef_426 U γ m μ else 0 := by
    intro m
    unfold IsZmodLtPred2 sumDef_426
    split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_product, h1]
  rw [sum_lt_lem_24 j _ hτ]
  simp only [IsMeasurableCardSumEqZeroPred]
  ring

theorem zmod_prop_of_measurable_disjoint_lem (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {U : ι → Set ℝ} (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (prop_fld_1338 : Pairwise (Function.onFun Disjoint U))
    (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p) (γ : ℕ → ι → ℝ≥0) (hγ : ∀ m, n ≤ m → γ m = 0) {φ : ℕ → ℝ → ℝ≥0} (hφ : ConvexMeasureNs1910 n φ) :
    (zmodDef_332 S n N' U γ φ E₁ E₂).ConvexMeasureNs310 ∧ (∀ s', ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) ((zmodDef_332 S n N' U γ φ E₁ E₂).convex_measure_eq_lem_120 s')) ∧
      (∀ s : OnePoint (ZMod p), (zmodDef_332 S n N' U γ φ E₁ E₂).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
        zmodDef_164 S n (fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + sumDef_426 U γ m μ - (N'.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ)
          (fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + (N'.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ) E₁ E₂ s) ∧
      ∀ (N : Finset (OnePoint (AlgClosureLoc6 p))) (z : OnePoint (AlgClosureLoc6 p) → W.M.F),
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂)) +
            ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) ≤
          ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (zmodDef_332 S n N' U γ φ E₁ E₂) := by
  classical
  set K := N'.card with hK
  set ε : ℝ≥0 := (K : ℝ≥0)⁻¹ with h_step_hyp_16728
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h_mvpoly_poly_eq_hyp_2 : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have h_le_hyp_8460 : (ε : ℝ) = (K : ℝ)⁻¹ := by rw [h_step_hyp_16728, NNReal.coe_inv, NNReal.coe_natCast]
  have h_le_hyp_3184 : (ε : ℝ) ≤ 3⁻¹ := by rw [h_le_hyp_8460]; exact inv_anti₀ (by norm_num) h_mvpoly_poly_eq_hyp_2
  have prop_fld_734 : ε ≤ 1 := by
    have : (ε : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  have h_matrix_eq_hyp_6 : ε ≤ 1 - ε := by
    rw [le_tsub_iff_right prop_fld_734]
    have : (ε : ℝ) + ε ≤ 1 := by linarith
    exact_mod_cast this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ × ι → CurveReduction p W.M, ξ = fun q => γ q.1 q.2 • zmodDef_20 S n N' (U q.2) q.1 E₁ E₂ :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : CurveReduction p W.M,
      c₀ = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))) := ⟨_, rfl⟩
  have h_mem_hyp_992 : ∀ q, ξ q = γ q.1 q.2 • zmodDef_20 S n N' (U q.2) q.1 E₁ E₂ := fun q => by rw [hξ]
  have hsum : zmodDef_332 S n N' U γ φ E₁ E₂ = core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
    rw [hξ, hc₀]
    rfl
  have h_le_hyp_11174 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).ConvexMeasureNs310 := fun q hq => by
    rw [h_mem_hyp_992]
    exact (convex_measure_prop_of_measurable_card_lem S hW (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) hk hE).smul _
  have h_step_hyp_45204 : c₀.ConvexMeasureNs310 := by
    rw [hc₀]
    exact MatrixLinearNs1664.convex_measure_ne_lem_100 _
  have h_supp_finite_hyp_4 : (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ).ConvexMeasureNs310 := (sum_le_lem_1296 _ ξ hfin ∅ fun _ => 0).1
  refine ⟨hsum ▸ h_supp_finite_hyp_4.box h_step_hyp_45204, ?_, ?_, ?_⟩
  · intro s' g hg
    have h_cont_hyp_126 : ∀ y : W.M.F, ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit) y = g • y := fun y => rfl
    have h_mem_hyp_2010 : ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀) =
        core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀ := by
      rw [convex_measure_eq_lem_1314, convex_measure_prop_lem_116]
      congr 1
      · refine CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 fun q hq => ?_
        rw [h_mem_hyp_992, zmodDef_20, zmodDef_324, artin_galois_eq_zero_of_mvpoly_poly_lem_26, artin_galois_eq_zero_of_mvpoly_poly_lem_26, ← convex_measure_prop_lem_426]
        have hz : (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit)
            (zmodDef_164 S n (IsPrimeZmodLtPred4 (q.1 + 1) (artinGaloisDef_1432 (U q.2))) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) E₁ E₂
              (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) =
            fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (q.1 + 1) (artinGaloisDef_1432 (U q.2))) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) E₁ E₂
              (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) := by
          funext v
          rw [h_cont_hyp_126]
          exact ConvexMeasureNs1348.ConvexMeasureConeNs2.convex_measure_prop_of_zmod_lem_134 S (ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq))
            (ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq).le) hE _ g hg
        rw [hz]
      · refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun t => ?_
        rw [ConvexMeasureNs1422.matrix_eq_lem_2718, hc₀, ConvexMeasureNs1422.convex_measure_eq_lem_5472, h_cont_hyp_126]
        exact ConvexMeasureNs1348.ConvexMeasureConeNs2.convex_measure_prop_of_zmod_lem_134 S hφ hφ hE _ g hg
    rw [hsum]
    calc g • (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).convex_measure_eq_lem_120 s' =
        ConvexMeasureNs826.matrix_linear_prop_lem_2170 (W.act.hom g) (W.prop_fld_1460 g Unit) ((core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).convex_measure_eq_lem_120 s') :=
          (h_cont_hyp_126 _).symm
      _ = (ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀)).convex_measure_eq_lem_120 s' :=
          (ConvexMeasureNs1422.matrix_eq_lem_2718 _ _ _ _).symm
      _ = (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ ⊞₂ c₀).convex_measure_eq_lem_120 s' := by rw [h_mem_hyp_2010]
  · intro s
    obtain ⟨ℒ, h_step_hyp_57356, hmem⟩ := convex_measure_mem_of_zmod_lem_2 S hE s
    have h_le_hyp_15198 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ConvexMeasureNs1910 n (IsConvexMeasureLtPred24 (U q.2) q.1 ε) :=
      fun q hq => convex_measure_prop_of_measurable_lem_22 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq)
    have h_ne_zero_hyp_1314 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ConvexMeasureNs1910 n (IsZmodLtPred2 (U q.2) q.1 ε) :=
      fun q hq => convex_measure_prop_of_measurable_lem_66 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) prop_fld_734
    have hfq : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (ξ q).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
        γ q.1 q.2 • zmodDef_164 S n (IsConvexMeasureLtPred24 (U q.2) q.1 ε) (IsZmodLtPred2 (U q.2) q.1 ε) E₁ E₂ s := by
      intro q hq
      rw [h_mem_hyp_992, ConvexMeasureNs1422.convex_measure_le_lem_1786, convex_measure_prop_of_measurable_card_lem_32 S hW (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) hk hE s]
    have h_mem_hyp_2944 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        γ q.1 q.2 • zmodDef_164 S n (IsConvexMeasureLtPred24 (U q.2) q.1 ε) (IsZmodLtPred2 (U q.2) q.1 ε) E₁ E₂ s ∈ ℒ :=
      fun q hq => h_step_hyp_57356.smul _ _ (hmem _ _ (h_le_hyp_15198 q hq) (h_ne_zero_hyp_1314 q hq))
    have hB : (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
        core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) fun q =>
          γ q.1 q.2 • zmodDef_164 S n (IsConvexMeasureLtPred24 (U q.2) q.1 ε) (IsZmodLtPred2 (U q.2) q.1 ε) E₁ E₂ s := by
      rw [convex_measure_eq_lem_2060 _ ξ _ ⟨ℒ, h_step_hyp_57356, fun q hq => (hfq q hq).symm ▸ h_mem_hyp_2944 q hq⟩ ?_]
      · exact CombinatoricsGraphVarNs.convex_measure_eq_lem_5068 hfq
      · intro q hq q' hq' coeff_ne_zero_of_val_lem
        rw [hfq q hq, hfq q' hq', h_mem_hyp_992, h_mem_hyp_992, convex_measure_le_lem_1476, convex_measure_le_lem_1476]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine card_prop_of_measurable_lem S hk hE (h_step_hyp_16730 q.2) (h_step_hyp_16730 q'.2) (hUI q.2) (hUI q'.2) (h_le_hyp_11174 q hq) (h_le_hyp_11174 q' hq') ?_ s
        by_cases hmm : q.1 = q'.1
        · exact Or.inr (convex_measure_eq_zero_of_disjoint_lem_4 (prop_fld_1338 fun h => coeff_ne_zero_of_val_lem (Prod.ext hmm h)))
        · exact Or.inl hmm
    have hr : c₀.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) = zmodDef_164 S n φ φ E₁ E₂ s := by
      rw [hc₀, ConvexMeasureNs1422.convex_measure_eq_lem_5472, zmod_eq_lem_828 S hφ hE s]
    have h_diff_on_diff_eventually_hyp : tensorLiouvilleDef_126 ((core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s))
        (c₀.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) ≤ tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ) c₀ := by
      rw [hB, hr, convex_measure_eq_lem_500, CombinatoricsGraphVarNs.sum_mem_lem_1902 h_step_hyp_57356 (hmem _ _ hφ hφ) h_mem_hyp_2944,
        convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 (Finset.range n ×ˢ Finset.univ) ξ) c₀]
      refine le_trans (Finset.sum_le_sum fun q hq => ?_) (sum_le_lem_618 c₀ _ ξ)
      rw [h_mem_hyp_992, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, hc₀]
      exact mul_le_mul_of_nonneg_left (card_zmod_le_of_measurable_lem S hW hk hE (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) hφ s)
        (by positivity)
    rw [hsum, ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ _ h_diff_on_diff_eventually_hyp, hB, hr, sum_mem_of_zmod_lem_4 S hE s _ _ _ _ h_le_hyp_15198 h_ne_zero_hyp_1314,
      ← convex_measure_eq_of_zmod_lem_370 S (sum_mem_lem_1888 _ fun q hq => combinatorics_graph_eq_lem_3096 (h_le_hyp_15198 q hq) _) hφ
        (sum_mem_lem_1888 _ fun q hq => combinatorics_graph_eq_lem_3096 (h_ne_zero_hyp_1314 q hq) _) hφ hE s,
      sum_mem_lem_1960 hγ φ prop_fld_734, sum_mem_lem_1962 hγ φ]
  · intro N z
    have h1 := (sum_le_lem_1296 _ ξ hfin N z).2
    have h2 := ConvexMeasureNs1422.convex_measure_le_lem_2942 N z h_supp_finite_hyp_4 h_step_hyp_45204
    have h3 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (ξ q) =
        (γ q.1 q.2 : ℝ) * ConvexMeasureNs1422.PolynomialRingsLemmasNs N z (zmodDef_20 S n N' (U q.2) q.1 E₁ E₂) := fun q _ => by
      rw [h_mem_hyp_992]
      exact ConvexMeasureNs1422.sum_mem_lem_910 N z _ _
    rw [Finset.sum_congr rfl h3] at h1
    rw [hc₀] at h2
    rw [hsum, hc₀]
    linarith

end AnalyticZeroFree.Cone
