module
public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticValues
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart41
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexLe4Part2
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456

open PlacedTensorLiouville ArtinDedekindLSeries.ArtinGaloisNs748

variable {T : Closed2} {ι : Type} [Fintype ι]

namespace CoreArithmeticNs2730

theorem core_arithmetic_mem_lem_82 : T.o ∈ T.C Unit := by
  have h := T.prop_fld_1106 Unit (T.matrix_mem_lem_52 Unit)
  rwa [PlacedTensorLiouville.Closed2.matrix_mem_lem_262] at h

theorem core_arithmetic_le_lem_6074 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded2 Λ E) (a : ℝ) :
    T.tensorPower (a + E) (T.o.pow ι) ≤ T.tensorPower a (Λ.pow ι) := by
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_mem_hyp_3262 : Λ.pow ι ∈ T.C ι := PlacedTensorLiouville.Closed2.witt_subspace_mem_of_witt_lem hΛ
  rw [PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 a E h_mem_hyp_2918]
  refine (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 a (T.submodule_lt_lem_10 E _ h_mem_hyp_2918) h_mem_hyp_3262).mpr ?_
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 E core_arithmetic_mem_lem_82]
  exact PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hb.1

theorem core_arithmetic_le_lem_2056 {Λ : T.Sub Unit} (hΛ : Λ ∈ T.C Unit) {E : ℝ} (hb : T.Bounded2 Λ E) (a : ℝ) :
    T.tensorPower a (Λ.pow ι) ≤ T.tensorPower (a + -E) (T.o.pow ι) := by
  have h_mem_hyp_2918 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_mem_hyp_3262 : Λ.pow ι ∈ T.C ι := PlacedTensorLiouville.Closed2.witt_subspace_mem_of_witt_lem hΛ
  rw [PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 a (-E) h_mem_hyp_2918]
  refine (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 a h_mem_hyp_3262 (T.submodule_lt_lem_10 (-E) _ h_mem_hyp_2918)).mpr ?_
  rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7308 (-E) core_arithmetic_mem_lem_82]
  exact PlacedTensorLiouville.CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hb.2

theorem core_arithmetic_eq_lem_14444 {A B : T.Sub ι} (hA : A ∈ T.C ι) (hB : B ∈ T.C ι) {c : ℝ} (hc : 0 ≤ c)
    (hBA : B ≤ A) (hAB : T.tensorPower c A ≤ B) (hfA : T.rel A (T.tensorPower c A) ≠ ∞) (hfB : T.rel B (T.tensorPower c B) ≠ ∞) :
    (T.rel B (T.tensorPower c B)).toReal = (T.rel A (T.tensorPower c A)).toReal := by
  have h_le_hyp_14984 : T.tensorPower c B ≤ T.tensorPower c A := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 c hB hA).mpr hBA
  have h_eq_hyp_8844 : T.tensorPower c B ≤ B := T.polynomial_rings_le_lem_388 c hc B hB
  have h_eq_hyp_76 : T.tensorPower c A ≤ A := T.polynomial_rings_le_lem_388 c hc A hA
  have hAB' : T.rel A B ≠ ∞ := ne_top_of_le_ne_top hfA (MatrixLinearNs938.convex_measure_le_lem_3936 _ A hAB)
  have matrix_linear_mem_lem_1776 : T.rel B A = 0 := T.convex_measure_eq_zero_lem_766 hBA
  have matrix_linear_ne_zero_lem_38 : T.rel (T.tensorPower c B) B = 0 := T.convex_measure_eq_zero_lem_766 h_eq_hyp_8844
  have matrix_linear_mem_lem_616 : T.rel (T.tensorPower c A) A = 0 := T.convex_measure_eq_zero_lem_766 h_eq_hyp_76
  have polynomialRingsDef_754 : T.rel (T.tensorPower c B) (T.tensorPower c A) = 0 := T.convex_measure_eq_zero_lem_766 h_le_hyp_14984
  have r1 : T.rel (T.tensorPower c A) (T.tensorPower c B) = T.rel A B := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_4098 c hA hB
  have e1 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7180 (S := A) (S' := B) (U := T.tensorPower c B) hAB' (by rw [matrix_linear_mem_lem_1776]; exact ENNReal.zero_ne_top)
    hfB (by rw [matrix_linear_ne_zero_lem_38]; exact ENNReal.zero_ne_top)
  have e2 := PlacedTensorLiouville.Closed2.convex_measure_eq_lem_7180 (S := A) (S' := T.tensorPower c A) (U := T.tensorPower c B) hfA
    (by rw [matrix_linear_mem_lem_616]; exact ENNReal.zero_ne_top) (by rw [r1]; exact hAB') (by rw [polynomialRingsDef_754]; exact ENNReal.zero_ne_top)
  simp only [PlacedTensorLiouville.Closed2.IsArtinGaloisLtPred2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, r1, ENNReal.toReal_zero, sub_zero] at e1 e2
  linarith

end CoreArithmeticNs2730

open CoreArithmeticNs2730

variable {Λ : T.Sub Unit}

theorem core_arithmetic_eq_lem_7930 (h : CoreArithmeticValuesNs T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded2 Λ E) {S : T.Sub ι}
    (hS : T.ConvexMeasureNs26 S) :
    (T.core_arithmetic_prop_lem_1400 Λ h).ConvexMeasureNs26 (Λ.pow ι ⊓ T.tensorPower (-E) S) ∧ (T.core_arithmetic_prop_lem_1400 Λ h).artinGaloisDef_56 (Λ.pow ι ⊓ T.tensorPower (-E) S) = T.artinGaloisDef_56 S := by
  obtain ⟨hSC, hSo, hSt⟩ := hS
  have h_step_hyp_12022 : T.o.pow ι ∈ T.C ι := T.prop_fld_1106 ι (T.matrix_mem_lem_52 ι)
  have h_card_le_hyp_426 : Λ ∈ T.C Unit := T.prop_fld_1106 Unit h.1
  have hQ : Λ.pow ι ∈ T.C ι := PlacedTensorLiouville.Closed2.witt_subspace_mem_of_witt_lem h_card_le_hyp_426
  have IsConvexMeasureExistsPred82 : T.tensorPower (-E) S ∈ T.C ι := T.submodule_lt_lem_10 (-E) S hSC
  have hX : Λ.pow ι ⊓ T.tensorPower (-E) S ∈ T.C ι := (T.C ι).inf_mem hQ IsConvexMeasureExistsPred82
  have hpure : (T.core_arithmetic_prop_lem_1400 Λ h).ConvexMeasureNs26 (Λ.pow ι ⊓ T.tensorPower (-E) S) := by
    refine ⟨hX, inf_le_left, fun t ht => ?_⟩
    show Λ.pow ι ⊓ T.tensorPower (-E) S ⊓ T.tensorPower t (Λ.pow ι) = T.tensorPower t (Λ.pow ι ⊓ T.tensorPower (-E) S)
    have key := congrArg (T.tensorPower (-E)) (hSt t ht)
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 (-E) hSC (T.submodule_lt_lem_10 t _ h_step_hyp_12022), ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 (-E) t h_step_hyp_12022,
      ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 (-E) t hSC, show -E + t = t + -E by ring] at key
    have h_mem_hyp_1032 : T.tensorPower t (Λ.pow ι) ≤ Λ.pow ι := T.polynomial_rings_le_lem_388 t ht _ hQ
    have mvpoly_poly_ideal_exists_lem_42 : T.tensorPower t (Λ.pow ι) ≤ T.tensorPower (t + -E) (T.o.pow ι) := core_arithmetic_le_lem_2056 h_card_le_hyp_426 hb t
    rw [PlacedTensorLiouville.Closed2.convex_measure_eq_lem_2640 t hQ IsConvexMeasureExistsPred82, ← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 t (-E) hSC, ← key]
    apply le_antisymm
    · exact le_inf inf_le_right (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans mvpoly_poly_ideal_exists_lem_42))
    · exact le_inf (le_inf (inf_le_left.trans h_mem_hyp_1032) (inf_le_right.trans inf_le_left)) inf_le_left
  refine ⟨hpure, ?_⟩
  set c : ℝ := 2 * E + 1 with h_step_hyp_53444
  have hc : 0 ≤ c := by rw [h_step_hyp_53444]; linarith
  have hcpos : 0 < c := by rw [h_step_hyp_53444]; linarith
  have h_step_hyp_62182 : T.rel (Λ.pow ι ⊓ T.tensorPower (-E) S) (T.tensorPower c (Λ.pow ι ⊓ T.tensorPower (-E) S)) =
      ENNReal.ofReal (c * (T.core_arithmetic_prop_lem_1400 Λ h).artinGaloisDef_56 (Λ.pow ι ⊓ T.tensorPower (-E) S)) :=
    PlacedTensorLiouville.Closed2.ConvexMeasureNs26.convex_measure_eq_lem_4098 hpure hc
  have h_step_hyp_39036 : T.rel S (T.tensorPower c S) = ENNReal.ofReal (c * T.artinGaloisDef_56 S) :=
    PlacedTensorLiouville.Closed2.ConvexMeasureNs26.convex_measure_eq_lem_4098 ⟨hSC, hSo, hSt⟩ hc
  have h_step_hyp_32580 : T.rel (T.tensorPower (-E) S) (T.tensorPower c (T.tensorPower (-E) S)) = T.rel S (T.tensorPower c S) := by
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 c (-E) hSC, add_comm c (-E), PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 (-E) c hSC,
      PlacedTensorLiouville.Closed2.convex_measure_eq_lem_4098 (-E) hSC (T.submodule_lt_lem_10 c S hSC)]
  have hsq : T.tensorPower c (T.tensorPower (-E) S) ≤ Λ.pow ι ⊓ T.tensorPower (-E) S := by
    refine le_inf ?_ (T.polynomial_rings_le_lem_388 c hc _ IsConvexMeasureExistsPred82)
    rw [← PlacedTensorLiouville.Closed2.core_arithmetic_eq_lem_15122 c (-E) hSC]
    calc T.tensorPower (c + -E) S ≤ T.tensorPower (c + -E) (T.o.pow ι) := (PlacedTensorLiouville.Closed2.submodule_abs_le_lem_32 _ hSC h_step_hyp_12022).mpr hSo
      _ ≤ T.tensorPower (0 + E) (T.o.pow ι) := PlacedTensorLiouville.Closed2.convex_measure_le_lem_3892 (by rw [h_step_hyp_53444]; linarith) h_step_hyp_12022
      _ ≤ T.tensorPower 0 (Λ.pow ι) := core_arithmetic_le_lem_6074 h_card_le_hyp_426 hb 0
      _ = Λ.pow ι := PlacedTensorLiouville.Closed2.convex_measure_mem_lem_46 hQ
  have heq := core_arithmetic_eq_lem_14444 IsConvexMeasureExistsPred82 hX hc inf_le_right hsq
    (by rw [h_step_hyp_32580, h_step_hyp_39036]; exact ENNReal.ofReal_ne_top) (by rw [h_step_hyp_62182]; exact ENNReal.ofReal_ne_top)
  rw [h_step_hyp_62182, h_step_hyp_32580, h_step_hyp_39036] at heq
  have h0 : 0 ≤ (T.core_arithmetic_prop_lem_1400 Λ h).artinGaloisDef_56 (Λ.pow ι ⊓ T.tensorPower (-E) S) := ENNReal.toReal_nonneg
  have h1 : 0 ≤ T.artinGaloisDef_56 S := ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal (mul_nonneg hc h0), ENNReal.toReal_ofReal (mul_nonneg hc h1)] at heq
  exact mul_left_cancel₀ hcpos.ne' heq

end ArtinDedekindLSeries.ArtinGaloisNs748.CoreArithmeticNs3456
