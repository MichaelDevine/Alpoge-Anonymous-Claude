module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
import Proofs.CoreArithmetic.TensorLiouvilleNs6MatrixEq2466
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart70
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

theorem convex_measure_eq_lem_7412 {T : PlacedTensorLiouville.Closed2} {X Y : T.Sub Unit} (hX : T.ConvexMeasureNs26 X) (hY : T.ConvexMeasureNs26 Y) :
    T.convexMeasureDef_562 X (T.o ⊔ T.tensorPower (-1) Y) = T.artinGaloisDef_56 (T.coreArithmeticDef_804 1 X ⊓ T.coreArithmeticDef_804 1 Y) := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := by
    simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976 (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have h_le_hyp_4622 : Y ∈ T.C Unit := hY.1
  have h_le_hyp_14208 : X ≤ T.o := by simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hX.2.1
  have h_step_hyp_23804 : Y ≤ T.o := by simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hY.2.1
  have hpX : T.tensorPower (-1) X ∈ T.C Unit := T.submodule_lt_lem_10 _ _ hXC
  have card_le_fld_18 : T.tensorPower (-1) Y ∈ T.C Unit := T.submodule_lt_lem_10 _ _ h_le_hyp_4622
  have hn : T.o ⊔ T.tensorPower (-1) Y ∈ T.L Unit := by
    have h := T.prop_fld_1992 0 _ card_le_fld_18
    rwa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022, sup_comm] at h
  have prop_fld_2238 : T.o ⊔ T.tensorPower (-1) Y ∈ T.C Unit := T.prop_fld_1106 Unit hn
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.tensorPower (-1) V := fun hV => by
    have h := PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (s := -1) (t := 0) (by norm_num) hV
    rwa [PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hV] at h
  have hle : T.o ⊔ T.tensorPower (-1) Y ≤ T.tensorPower (-1) T.o :=
    sup_le (mvpoly_poly_ideal_exists_lem_42 h_step_hyp_12022) ((PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ h_le_hyp_4622 h_step_hyp_12022).2 h_step_hyp_23804)
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_3988 hX hn hle, PlacedTensorLiouville.Closed2.matrix_mem_lem_262, PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2]
  have h_step_hyp_31534 : X ≤ (T.o ⊔ T.tensorPower (-1) Y) ⊓ T.tensorPower (-1) X := le_inf (h_le_hyp_14208.trans le_sup_left) (mvpoly_poly_ideal_exists_lem_42 hXC)
  have h0 : T.rel X ((T.o ⊔ T.tensorPower (-1) Y) ⊓ T.tensorPower (-1) X) = 0 := by
    rw [CoreArithmeticNs3730.matrix_linear_le_lem_34 _ (B' := X) (by rw [inf_eq_left.2 h_step_hyp_31534, inf_idem]), CoreArithmeticNs3730.matrix_linear_eq_zero_lem_1078]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.tensorPower 1 (T.tensorPower (-1) V) = V := fun hV => by
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hV]
  have hA' : T.tensorPower 1 ((T.o ⊔ T.tensorPower (-1) Y) ⊓ T.tensorPower (-1) X) = (T.tensorPower 1 T.o ⊔ Y) ⊓ X := by
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 _ prop_fld_2238 hpX, PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2176 _ h_step_hyp_12022 card_le_fld_18, e h_le_hyp_4622, e hXC]
  have hpure : X ⊓ T.tensorPower 1 T.o = T.tensorPower 1 X := by
    simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.tensorPower (-1) Y) ⊓ T.tensorPower (-1) X) X =
      T.rel ((T.tensorPower 1 T.o ⊔ Y) ⊓ X) (T.tensorPower 1 T.o) := by
    rw [← PlacedTensorLiouville.Closed2.convex_measure_eq_lem_4098 1 ((T.C Unit).inf_mem prop_fld_2238 hpX) hXC, hA', ← hpure]
    exact CoreArithmeticNs3730.matrix_linear_le_lem_34 _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.tensorPower 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have h_le_hyp_860 : T.coreArithmeticDef_804 1 X ⊓ T.coreArithmeticDef_804 1 Y = (T.tensorPower 1 T.o ⊔ Y) ⊓ X ⊔ T.tensorPower 1 T.o := by
    simp only [PlacedTensorLiouville.Closed2.coreArithmeticDef_804, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.tensorPower 1 T.o ≤ T.tensorPower 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← CoreArithmeticNs3730.matrix_linear_eq_lem_12718, ← h_le_hyp_860]
  simp only [PlacedTensorLiouville.Closed2.artinGaloisDef_56, PlacedTensorLiouville.Closed2.matrix_mem_lem_262]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem convex_measure_eq_lem_2918 (Z : CoreArithmeticNs2216 B ι R) (S U : M.Sub Unit) :
    B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 S) (B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U)) = ConvexMeasureNs826.matrixLinearDef_900 (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← TensorLiouvilleNs6.core_arithmetic_eq_lem_12926 Z S U]
  exact convex_measure_eq_lem_7412 (B.prop_fld_224 S).1 (B.prop_fld_224 U).1

theorem convex_measure_eq_lem_5372 (U : M.Sub Unit) :
    (B.norm_iff_lem.val_fld_6074 (FilteredRingGrading.propIndicator U)).pt.1 = B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U) := by
  have h_step_hyp_12022 : B.T.o ∈ B.T.C Unit := by
    simpa only [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] using PlacedTensorLiouville.Closed2.convex_measure_le_lem_3976 (T := B.T) (ι := Unit)
  have h_det_ne_zero_hyp_60 : B.IsPolynomialRingsExistsPred102 U ∈ B.T.C Unit := (B.prop_fld_224 U).1.1
  have h_step_hyp_58776 : B.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit) = B.T.o := B.norm_iff_lem.core_arithmetic_eq_lem_14748
  have h_step_hyp_3612 : B.IsPolynomialRingsExistsPred102 (⊥ : M.Sub Unit) = ⊥ := B.norm_iff_lem.matrix_eq_lem_1346
  have hfin : (Set.range (FilteredRingGrading.propIndicator U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs <;> simp
  refine (B.norm_iff_lem.prop_fld_572 (FilteredRingGrading.propIndicator U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.tensorPower (-β) (B.IsPolynomialRingsExistsPred102 ((FilteredRingGrading.propIndicator U).step β)) ≤ B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U)
    rw [FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs with h1 h2
    · rw [h_step_hyp_58776]
      exact (B.T.polynomial_rings_le_lem_388 (-β) (by linarith) B.T.o h_step_hyp_12022).trans le_sup_left
    · exact (PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by linarith : (-1 : ℝ) ≤ -β) h_det_ne_zero_hyp_60).trans le_sup_right
    · rw [h_step_hyp_3612, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_446]
      exact bot_le
  · have h0 : B.T.tensorPower (-0) (B.IsPolynomialRingsExistsPred102 ((FilteredRingGrading.propIndicator U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, FilteredRingGrading.convex_measure_le_lem_3596 U le_rfl, h_step_hyp_58776, PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 h_step_hyp_12022] at h0
  · have h1 : B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 ((FilteredRingGrading.propIndicator U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [FilteredRingGrading.convex_measure_eq_lem_3612] at h1

theorem convex_measure_eq_lem_4338 (Z : CoreArithmeticNs2216 B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) = tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (Z.red U)).matrix_linear_eq_lem_3254 := by
  have hn := convex_measure_eq_lem_5372 (B := B) U
  have core_arithmetic_le_lem_1142 : B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U) ∈ B.T.L Unit := hn ▸ (B.norm_iff_lem.val_fld_6074 (FilteredRingGrading.propIndicator U)).pt.2
  have matrix_linear_exists_lem_288 : (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)).pt.1 =
      B.T.tensorPower (-(-ConvexMeasureNs826.matrixLinearDef_900 U)) (B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U)) := by
    rw [neg_neg, ← hn, ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_3758]
    exact B.norm_iff_lem.convex_measure_eq_lem_2114 _
  have h0 : B.norm_iff_lem.convex_measure_eq_lem_7024 (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) = 0 := (B.norm_iff_lem.abs_eq_zero_lem_218 (FilteredRingGrading.propIndicator U) 0).2.1
  have key : ∀ β : ℝ, B.T.convexMeasureDef_562 (B.IsPolynomialRingsExistsPred102 (y.step β))
      (B.T.tensorPower (-(-ConvexMeasureNs826.matrixLinearDef_900 U)) (B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U))) =
      (PlacedTensorLiouville.val (Z.red U ⊓ (Z.primeDef_126 y).step β) - if β ≤ 0 then PlacedTensorLiouville.val (Z.red U) else 0) -
        ConvexMeasureNs826.matrixLinearDef_900 U * (PlacedTensorLiouville.val (y.step β) - if β ≤ 0 then PlacedTensorLiouville.mass_2 (M.Sub Unit) else 0) := by
    intro β
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7230 (B.prop_fld_224 _).1 core_arithmetic_le_lem_1142, convex_measure_eq_lem_2918 Z, (B.prop_fld_224 _).2, CoreArithmeticNs2216.convex_measure_eq_lem_2754]
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.sum_mem_lem_2074, B.convex_measure_eq_lem_1214, inf_comm]
    split_ifs <;> ring
  have h_eq_hyp_6674 : MeasureTheory.Integrable fun a : ℝ =>
      PlacedTensorLiouville.val (y.step a) - if a ≤ 0 then PlacedTensorLiouville.mass_2 (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, PlacedTensorLiouville.mass_2] using FilteredRingGrading.integrable_le_lem_4 (⊤ : M.Sub Unit) y
  rw [B.norm_iff_lem.integral_eq_lem_404 y hy _ h0, matrix_linear_exists_lem_288]
  rw [show (fun β => B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (y.step β))
      (B.T.tensorPower (-(-ConvexMeasureNs826.matrixLinearDef_900 U)) (B.T.o ⊔ B.T.tensorPower (-1) (B.IsPolynomialRingsExistsPred102 U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (FilteredRingGrading.integrable_le_lem_4 _ _) (h_eq_hyp_6674.const_mul _),
    MeasureTheory.integral_const_mul, FilteredRingGrading.convex_measure_eq_lem_3122 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact Z.val_fld_6486), convex_measure_eq_lem_500, FilteredRingGrading.integral_le_lem_134, (Z.convex_measure_eq_lem_1674 y).1,
    FilteredRingGrading.convex_measure_eq_lem_3758, ← FilteredRingGrading.abs_integral_le_lem y, ConvexMeasureNs826.convex_measure_eq_lem_1920, Z.convex_measure_eq_lem_6836]
  ring

theorem convex_measure_eq_lem_4052 (Z : CoreArithmeticNs2216 B ι R) (y : M.F) (U : M.Sub Unit) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) = tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (Z.red U)).matrix_linear_eq_lem_3254 := by
  have h0 : B.norm_iff_lem.convex_measure_eq_lem_7024 (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) = 0 := (B.norm_iff_lem.abs_eq_zero_lem_218 (FilteredRingGrading.propIndicator U) 0).2.1
  have hf : Continuous fun y : M.F => B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) Chain2.o))
        fun y : M.F => B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.norm_iff_lem.abs_eq_zero_lem_218 y y').2.2.2.2 (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) Chain2.o h0 B.norm_iff_lem.convex_measure_eq_zero_lem_570
      rw [B.norm_iff_lem.convex_measure_eq_zero_lem_268, B.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact B.convex_measure_eq_lem_1214) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (Z.red U)).matrix_linear_eq_lem_3254 := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.primeDef_126 y).matrix_linear_eq_lem_3254 :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (FilteredRingGrading.abs_le_lem_1176 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact Z.val_fld_6486) _ _).trans (Z.core_arithmetic_le_of_prime_lem_46 y y')
    exact cont_eq_lem_206.comp (hr.continuous.prodMk continuous_const)
  have polynomial_rings_eq_lem_148 : IsClosed {y : M.F | B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) =
      tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (Z.red U)).matrix_linear_eq_lem_3254} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (FilteredRingGrading.propIndicator U)) =
      tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator (Z.red U)).matrix_linear_eq_lem_3254} := fun y hy => convex_measure_eq_lem_4338 Z hy U
  exact polynomial_rings_eq_lem_148.closure_subset_iff.2 hsub (FilteredRingGrading.abs_eq_lem_1412 y)

end ArtinDedekindLSeries.ConvexMeasureIncNs
