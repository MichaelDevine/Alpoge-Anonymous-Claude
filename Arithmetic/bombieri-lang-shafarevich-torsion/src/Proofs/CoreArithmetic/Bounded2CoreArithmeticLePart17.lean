import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

private theorem core_arithmetic_le_lem_4666 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊔ a') (b ⊔ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.convex_measure_le_lem_3904 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊔ a') (b ⊔ a') (b ⊔ b'), ConvexMeasureNs2062.convex_measure_le_lem_3904 a b a']

private theorem core_arithmetic_le_lem_4044 {L : Type*} [Lattice L] [ConvexMeasureNs2062 L] (a a' b b' : L) :
    ConvexMeasureNs2062.convexMeasureDef_34 (a ⊓ a') (b ⊓ b') ≤ ConvexMeasureNs2062.convexMeasureDef_34 a b + ConvexMeasureNs2062.convexMeasureDef_34 a' b' := by
  have right := ConvexMeasureNs2062.mono_le_lem_122 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (a ⊓ a') (b ⊓ a') (b ⊓ b'), ConvexMeasureNs2062.mono_le_lem_122 a b a']

private theorem core_arithmetic_le_lem_3588 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have h_step_hyp_39990 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.core_arithmetic_le_lem_4090
  have hq := hK.core_arithmetic_le_lem_4584 60
  have h_eq_hyp_32 := hK.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 20) (by norm_num)
  have h_eq_hyp_8068 := (hK.core_arithmetic_le_lem_4584 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.core_arithmetic_le_lem_820
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.core_arithmetic_le_lem_5734
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have matrix_linear_eq_lem_9940 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have matrix_linear_eq_lem_662 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hq.le).trans e2

theorem core_arithmetic_eq_lem_23112 : IsCoreArithmeticEqPred1880 := by
  intro val_fld_2900 A n ι _ _ K dep τ a hK _ T T' U U' ϱ h_step_hyp_29182 c c' hT
  have convexMeasureDef_102 := val_fld_2900 K.S
  obtain ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2, matrix_linear_ne_zero_lem_350⟩ := hT
  have hD := hK.core_arithmetic_le_lem_4090
  have hμ := hK.core_arithmetic_le_lem_5734
  refine ⟨fun h_lt_hyp_82 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨h_mem_hyp_3980, deriv_coeff_nat_deg_le_lem_2.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      convexMeasureDef_102.mono matrix_linear_ne_zero_lem_350 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans h_lt_hyp_82⟩
  obtain ⟨h_step_hyp_23780, h_step_hyp_53506, h_step_hyp_6138⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, h_step_hyp_13474⟩ := K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.sup T T' h_mem_hyp_3980 h_step_hyp_23780
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.core_arithmetic_le_lem_4584 60
    positivity
  have hX : 4 - A.deg_ne_lem T - A.deg_ne_lem T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have h_card_hyp_132 := core_arithmetic_le_lem_3588 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.deg_ne_lem T - A.deg_ne_lem T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have h_eq_hyp_7584 := convexMeasureDef_102.and (convexMeasureDef_102.and matrix_linear_ne_zero_lem_350 h_step_hyp_6138) (convexMeasureDef_102.prop_fld_698 bsup hsum hε)
  have h_eq_hyp_5426 := convexMeasureDef_102.and (convexMeasureDef_102.and matrix_linear_ne_zero_lem_350 h_step_hyp_6138) (convexMeasureDef_102.prop_fld_698 h_step_hyp_13474 hsum hε)
  refine ⟨⟨ConvexMeasureReductionNs.convex_measure_eq_lem_6516 h_mem_hyp_3980 h_step_hyp_23780, ?_, convexMeasureDef_102.mono h_eq_hyp_7584 count fun P _ hP E hE => ?_⟩,
    ⟨ConvexMeasureReductionNs.convex_measure_eq_lem_690 h_mem_hyp_3980 h_step_hyp_23780, ?_, convexMeasureDef_102.mono h_eq_hyp_5426 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [core_arithmetic_le_lem_4666 (A.zmodZmodDef P T) (A.zmodZmodDef P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.zmodZmodDef P (T ⊔ T')) (A.zmodZmodDef P T ⊔ A.zmodZmodDef P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [core_arithmetic_le_lem_4044 (A.zmodZmodDef P T) (A.zmodZmodDef P T') (U P E) (U' P E),
      ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (A.zmodZmodDef P (T ⊓ T')) (A.zmodZmodDef P T ⊓ A.zmodZmodDef P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
