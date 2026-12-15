module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810PolyProd16
public import Proofs.MatrixLinear.CoreArithmeticNs1810MatrixLinearLt
public import Proofs.CoreArithmetic.CoreArithmeticNs1810LogLe738
public import Proofs.ConvexMeasure.ConvexMeasureNs1684ConvexMeasureLe
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CoreArithmeticNs3950

namespace CoreArithmeticNs1990

variable {A : MatrixLinearNs110} {k : ℕ}

theorem sum_eq_lem_2474 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 U) = ∑ v, ∑ m, ConvexMeasureNs826.matrixLinearDef_900 (U v m) := by
  unfold coreArithmeticDef_1480
  rw [ConvexMeasureNs826.card_sum_eq_lem_26]
  simp only [ConvexMeasureNs2026.sum_eq_lem_2432]

theorem sum_eq_lem_1012 (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def coreArithmeticDef_2946 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def coreArithmeticDef_1848 : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def coreArithmeticDef_1388 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem sum_eq_lem_2566 (z : Fin k → A.M.F) : coreArithmeticDef_778 z 1 = coreArithmeticDef_1480 (coreArithmeticDef_1388 z) := rfl

theorem sum_eq_lem_1746 (z : Fin k → A.M.F) :
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 (coreArithmeticDef_1388 z)) = ∑ v, (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 1) + ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0)) ∧
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 (coreArithmeticDef_2946 z)) = ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0) ∧
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_1480 (coreArithmeticDef_1848 (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_eq_lem_2474]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_1012]
    simp [coreArithmeticDef_1388]
  · rw [sum_eq_lem_2474]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_1012]
    simp [coreArithmeticDef_2946, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  · rw [sum_eq_lem_2474]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_1012]
    simp [coreArithmeticDef_1848, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.card_eq_lem_38, A.toConvexMeasureNs210.mass]

theorem core_arithmetic_le_lem_2236 (y : A.M.F) (a : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 (y.step a) ≤ 1 := by
  calc ConvexMeasureNs826.matrixLinearDef_900 (y.step a) ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) := ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top
    _ = 1 := by simp [ConvexMeasureNs826.card_eq_lem_38, A.toConvexMeasureNs210.mass]

theorem chains_2 (z : Fin k → A.M.F) (hz : ∀ v, A.ConvexMeasureReductionNs2 (z v)) :
    (∀ v, Monotone (coreArithmeticDef_1388 z v)) ∧ (∀ v, Monotone (coreArithmeticDef_2946 z v)) ∧ (∀ v, Monotone (coreArithmeticDef_1848 (A := A) (k := k) v)) ∧
    (∀ v m, coreArithmeticDef_2946 z v m ≤ coreArithmeticDef_1388 z v m) ∧ (∀ v m, coreArithmeticDef_2946 z v m ≤ coreArithmeticDef_1848 (A := A) (k := k) v m) ∧
    (∀ v m, A.ConvexMeasureNs104 (coreArithmeticDef_1388 z v m)) ∧ (∀ v m, A.ConvexMeasureNs104 (coreArithmeticDef_2946 z v m)) ∧ (∀ v m, A.ConvexMeasureNs104 (coreArithmeticDef_1848 (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [coreArithmeticDef_2946]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [coreArithmeticDef_1848]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [coreArithmeticDef_2946, coreArithmeticDef_1388]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [coreArithmeticDef_2946, coreArithmeticDef_1848]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [coreArithmeticDef_2946]
    split_ifs
    · exact MatrixLinearNs110.convex_measure_eq_lem_6724
    · exact (hz v).2 _
  · intro v m
    simp only [coreArithmeticDef_1848]
    split_ifs
    · exact MatrixLinearNs110.convex_measure_eq_lem_6724
    · exact MatrixLinearNs110.convex_measure_eq_lem_3958

end CoreArithmeticNs1990

open CoreArithmeticNs1990

theorem log_inj_abs_le_lem_8 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.ConvexMeasureReductionNs2 (z v)) →
    (∀ v, ConvexMeasureNs836 (z v) R) →
      ArtinGaloisNs2456 node d 1 (coreArithmeticDef_778 z 1) ≤ C * k * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (z v) ^ 2 + C * coreArithmeticDef_2634 (6 * k) := by
  obtain ⟨C0, val_fld_5594⟩ := convex_measure_le_lem_2890
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH coreArithmeticDef_2740 hz hR => ?_⟩
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ideal_iff_lem_88 : 0 ≤ coreArithmeticDef_2634 (6 * k) := combinatorics_graph_le_lem_294 _
  have h_le_hyp_15100 : 0 ≤ max C0 0 := le_max_right _ _
  have h_step_hyp_40238 : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨h_le_hyp_5492, hmM, h_abs_le_hyp_60, h_val_hyp_138, h_sum_hyp_116, h_step_hyp_60128, h_mem_hyp_3364, hwB⟩ := chains_2 z hz
  have h1 := val_fld_5594 A d k node H 1 (coreArithmeticDef_1388 z) (coreArithmeticDef_2946 z) hinj hH coreArithmeticDef_2740 le_rfl h_le_hyp_5492 hmM h_val_hyp_138 h_step_hyp_60128 h_mem_hyp_3364
  have h2 := val_fld_5594 A d k node H 1 (coreArithmeticDef_1848 (A := A)) (coreArithmeticDef_2946 z) hinj hH coreArithmeticDef_2740 le_rfl h_abs_le_hyp_60 hmM h_sum_hyp_116 hwB h_mem_hyp_3364
  have h0 : ArtinGaloisNs2456 node d 1 (coreArithmeticDef_1480 (coreArithmeticDef_1848 (A := A) (k := k))) = 0 := matrix_linear_eq_zero_of_inj_lem_2 node d hinj
  obtain ⟨inj_eq_lem_382, MvpolyPolyCardStruct14, h_le_hyp_10052⟩ := sum_eq_lem_1746 z
  rw [inj_eq_lem_382, MvpolyPolyCardStruct14] at h1
  rw [h_le_hyp_10052, MvpolyPolyCardStruct14] at h2
  have hA : ∑ v, (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 1) + ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0)) - ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0) =
      ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0) = ∑ v, (1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have h_eq_hyp_8490 := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 1) := Finset.sum_nonneg fun v _ => ConvexMeasureNs826.matrix_le_lem_220 _
  have hb : 0 ≤ ∑ v, (1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [core_arithmetic_le_lem_2236 (z v) 0]
  have hD : ∑ v, ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 1) + ∑ v, (1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step 0)) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := ConvexMeasureNs1684.convex_measure_le_lem_938 (hR v)
    linarith
  have hN : 0 ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_40238 hk) diff_on_diff_exists_lem_8
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_right h_step_hyp_40238 ideal_iff_lem_88
  have matrix_linear_eq_lem_662 := mul_nonneg hN hK0
  rw [sum_eq_lem_2566]
  nlinarith [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_eq_hyp_8490, h2']

end CoreArithmeticNs3950

end ArtinDedekindLSeries.CoreArithmeticNs1810
