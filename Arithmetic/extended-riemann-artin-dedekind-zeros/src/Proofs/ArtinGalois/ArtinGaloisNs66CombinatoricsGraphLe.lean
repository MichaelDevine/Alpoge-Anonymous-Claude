module

public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGalois196
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart8
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearLe
public import Proofs.ArtinGalois.ArtinGaloisNs66WittSubspaceEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.PolynomialRingsNs2332Swap
public import Proofs.CoreArithmetic.PolynomialRingsNs2332WittSubspace534
public import Proofs.CoreArithmetic.CoreArithmeticNs824ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2946ArtinGaloisLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2602CoreArithmetic1534
public import Proofs.ConvexMeasure.ConvexMeasureNs186PolynomialRingsIffPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1698

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}

theorem combinatorics_graph_le_lem_3158 {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem artin_galois_le_lem_3510 {n x MvpolyPolyStruct30 T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (h_le_hyp_776 : 1 ≤ MvpolyPolyStruct30) (hT : 100 ≤ T) (h_step_hyp_54742 : x ^ 2 ≤ MvpolyPolyStruct30)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * MvpolyPolyStruct30 := by
  have h_eq_hyp_7790 : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h_le_hyp_3066 : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := combinatorics_graph_le_lem_3158 hx h_le_hyp_776 h_step_hyp_54742
  have h2 : n ^ 2 ≤ (2 * MvpolyPolyStruct30) ^ 2 := by nlinarith
  nlinarith

end ArtinGaloisNs1698

open ArtinGaloisNs1698 in
theorem exp_le_lem_258 : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_step_hyp_47426 h_step_hyp_44734 : Type) [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] (N : ℕ) [NeZero N]
    (AlgebraicNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ArtinGaloisStruct10 w.toExt)
    (p : CoreArithmeticNs226 L) (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p) (Q : ArtinGaloisNs2042 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + K * Q.MvpolyPolyStruct30 ^ K * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h_step_hyp_47426 h_step_hyp_44734 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 core_arithmetic_le_lem_5848 N core_arithmetic_le_lem_5370 AlgebraicNumbers core_arithmetic_le_lem_5186 C core_arithmetic_le_lem_2266 core_arithmetic_le_lem_6098 cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hθ₀ := Q.prop_fld_2312
  have h_le_hyp_776 := Q.prop_fld_1400
  have h_step_hyp_61424 : 0 ≤ Q.val_fld_6330 + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices h_eq_hyp_1326 : tensorLiouvilleDef_126 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100 ≤
      tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + 100 * Q.MvpolyPolyStruct30 ^ 6 * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have core_arithmetic_eq_lem_23628 : Q.MvpolyPolyStruct30 ^ 6 ≤ Q.MvpolyPolyStruct30 ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_776 (by norm_num)
    have hXe : 0 ≤ (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg h_step_hyp_61424 _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := Q.prop_fld_620 Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs2946.log_le_lem_1112 hT (NumberField.house_nonneg _) (Q.D.inf_place_exp_le_lem_6 _)
  have h_le_hyp_7018 := ArtinGaloisNs750.artin_galois_le_of_log_lem_2 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
  have h_le_hyp_6690 := ArtinGaloisNs750.artin_galois_le_lem_62 (D := Q.E) Q.u' Q.val_fld_6248
  have hnx := Q.abs_le_lem_2132.1
  have hny := Q.abs_le_lem_2132.2.2
  have h_le_hyp_1146 : norm_integral_eq_of_measurable_lem Q.D.polynomialRingsDef_44 ≤ 2 * Q.MvpolyPolyStruct30 := artin_galois_le_lem_3510 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) h_le_hyp_776 hT hnx h_le_hyp_7018
  have h_le_hyp_12562 : norm_integral_eq_of_measurable_lem Q.E.polynomialRingsDef_44 ≤ 2 * Q.MvpolyPolyStruct30 := artin_galois_le_lem_3510 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) h_le_hyp_776 hT hny h_le_hyp_6690
  have h_step_hyp_45650 : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 = norm_integral_eq_of_measurable_lem Q.D.polynomialRingsDef_44 := (Q.artin_galois_eq_lem_8462 (S.zmodZmodDef Q.u')).1
  have h_sum_mem_hyp_118 : norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 = norm_integral_eq_of_measurable_lem Q.E.polynomialRingsDef_44 := (Q.artin_galois_eq_lem_8462 (S.zmodZmodDef Q.u')).2.1
  have h_step_hyp_45944 := combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) h_le_hyp_776 hnx
  have h_step_hyp_10584 := combinatorics_graph_le_lem_3158 (convex_measure_eq_zero_lem_728 _) h_le_hyp_776 hny
  rcases le_or_gt 1 (Q.val_fld_6330 + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (abs_le_lem_606 Q.artinGaloisDef_196 Q.IsArtinGaloisExistsPred100)).2
    have h2 := (abs_le.mp (abs_le_lem_606 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u'))).1
    rw [h_step_hyp_45650, h_sum_mem_hyp_118] at h1
    have hXe : 1 ≤ (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.MvpolyPolyStruct30 * Q.MvpolyPolyStruct30 ≤ Q.MvpolyPolyStruct30 ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ h_le_hyp_776 (by norm_num)
    have hp1 : norm_integral_eq_of_measurable_lem Q.D.polynomialRingsDef_44 * norm_integral_eq_of_measurable_lem Q.E.polynomialRingsDef_44 ≤ 2 * Q.MvpolyPolyStruct30 * (2 * Q.MvpolyPolyStruct30) :=
      mul_le_mul h_le_hyp_1146 h_le_hyp_12562 (convex_measure_eq_zero_lem_728 _) (by linarith)
    have hp2 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef (Q.xs Q.D.c₀)) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ≤ Q.MvpolyPolyStruct30 * Q.MvpolyPolyStruct30 :=
      mul_le_mul h_step_hyp_45944 h_step_hyp_10584 (convex_measure_eq_zero_lem_728 _) (by linarith)
    have h_diff_hyp : 0 ≤ Q.MvpolyPolyStruct30 ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe h_diff_hyp
    nlinarith
  ·
    have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.exp_eventually_lem_18.1.2.2.2.1
    have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
    have h_lt_hyp_1032 := g.val_fld_6058
    have h_le_hyp_11700 : g.β ≤ Q.E.MatrixLinearNs2022.MatrixLinearNs298 := Q.E.MatrixLinearNs2022.prop_fld_398
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_le_hyp_9728 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have h_le_hyp_1520 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have h_le_hyp_12104 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have h_le_hyp_4522 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have h_le_hyp_11646 : 0 < Real.exp (-g.η) := Real.exp_pos _
    have h_not_hyp_54 : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have h_le_hyp_15048 : 0 ≤ Q.E.lo := by linarith [Q.E.convex_measure_le_lem_1784]
    have h_lt_hyp_202 : 0 ≤ Q.E.hi := h_le_hyp_15048.trans Q.E.lo_le
    have h_lt_hyp_416 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.MvpolyPolyStruct30 :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le h_le_hyp_4522).trans Q.val_fld_5628.2
    have hZT : Q.MvpolyPolyStruct30 ≤ sc.T ^ 2 := by
      refine Q.prop_fld_2062.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, h_cont_hyp_32⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_le_hyp_11646.le⟩, rfl⟩
    obtain ⟨h_step_hyp_23626, h_step_hyp_61750⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, h_ne_zero_hyp_1696.le⟩, rfl⟩
    obtain ⟨zmodDef_76, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, h_le_hyp_15048⟩, rfl⟩
    have h_le_hyp_10488 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_cont_hyp_32, NNReal.coe_one]; exact h_not_hyp_54
    have h_ne_zero_hyp_2022 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_hyp_32]; exact h_le_hyp_11646
    have h_deriv_norm_le_hyp_2 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_le_hyp_10488
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * zmodDef_76) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, h_cont_hyp_32, hloc]
      norm_cast
    obtain ⟨ε, h_deriv_coeff_eq_hyp_2⟩ : ∃ e : ℝ≥0, e = (1 - θ) * h_step_hyp_23626 := ⟨_, rfl⟩
    have h_step_hyp_10716 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [h_deriv_coeff_eq_hyp_2, NNReal.coe_mul, NNReal.coe_sub h_le_hyp_10488.le, NNReal.coe_one, h_cont_hyp_32, h_step_hyp_61750]
    have hε0 : 0 < ε := by
      rw [h_deriv_coeff_eq_hyp_2]; exact mul_pos h_deriv_norm_le_hyp_2 (by rw [← NNReal.coe_pos, h_step_hyp_61750]; exact h_ne_zero_hyp_1696)
    have h_norm_hyp_50 : ε / (1 - θ) = h_step_hyp_23626 := by rw [h_deriv_coeff_eq_hyp_2, mul_div_cancel_left₀ _ h_deriv_norm_le_hyp_2.ne']
    have h_step_hyp_60990 : (t : ℝ) ≤ g.β * Q.MvpolyPolyStruct30 := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg h_le_hyp_4522 h_le_hyp_15048) h_not_hyp_54.le).trans h_lt_hyp_416
    obtain ⟨V₁, hV₁, h_step_hyp_42662, h_step_hyp_56138⟩ := Q.prop_fld_1694 Q.v₁
    rw [← Q.val_fld_4746] at h_step_hyp_42662
    have hOr : ∀ q, 2 * IsArtinGaloisEqPred842 sc g ≤ q → S.res.CoreArithmeticNs28 Q.E.cur.D.matrixLinearDef_38 OnePoint.infty q ≤ Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 :=
      fun q hq => ArtinGaloisNs750.artin_galois_le_lem_1566 (D := Q.E) Q.v₁ V₁ hV₁ h_step_hyp_42662 (Q.us Q.v₁) h_step_hyp_56138 Q.val_fld_6330 hθ₀ Q.val_fld_172 q hq
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have h_le_hyp_13260 : 0 < Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by linarith
    have h_le_hyp_12116 : 0 ≤ Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 := by
      unfold ArtinGaloisNs750.witt_subspace_eq_lem_2268
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have h_eq_hyp_7790 : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have h_le_hyp_12366 : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨matrix_linear_mem_lem_2394, h_step_hyp_46588⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.val_fld_6330 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298)) + g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) := ⟨_, rfl⟩
    have h_le_hyp_9912 : 0 ≤ Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298) := by positivity
    have h_le_hyp_6118 : 0 ≤ g.β * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) := by positivity
    have h_le_hyp_11816 : 0 ≤ g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := convex_measure_eq_zero_lem_728 (S.zmodZmodDef Q.u'); positivity
    have h_le_hyp_8302 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.val_fld_6330 + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298)) := by positivity
    have hY : Q.E.CoreArithmeticNs2796 Q.E.Y = Q.D.CoreArithmeticNs2796 Q.D.Y := by simp only [ArtinGaloisNs750.CoreArithmeticNs2796, Q.witt_subspace_eq_lem_2884]
    have h_step_hyp_57148 : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_step_hyp_48892 : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_step_hyp_25372 : Q.E.artinGaloisDef_346 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_step_hyp_20706 : Q.D.artinGaloisDef_346 = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_step_hyp_34948 : Q.IsArtinGaloisExistsPred100 = (ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 p.1.P) (M := S.R))^[Q.b'] Q.E.polynomialRingsDef_44 := rfl
    have h_step_hyp_44974 : Q.artinGaloisDef_196 = (ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 p.1.P) (M := S.R))^[Q.b] Q.D.polynomialRingsDef_44 := rfl
    have hg1 : (t : ℝ) * (Q.E.sumDef_244 + Q.val_fld_6330) / θ - matrix_linear_mem_lem_2394 ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (θ⁻¹ • (t • Q.D.CoreArithmeticNs2796 Q.D.Y)) Q.IsArtinGaloisExistsPred100 := by
      have hs : θ⁻¹ • (t • Q.D.CoreArithmeticNs2796 Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * zmodDef_76) • Q.D.CoreArithmeticNs2796 Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ h_ne_zero_hyp_2022.ne']
      have coeff_ne_zero_of_val_lem : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, h_step_hyp_34948, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_6368, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_of_prime_lem,
        mul_div_cancel_left₀ _ coeff_ne_zero_of_val_lem]
      have polynomial_rings_le_of_mvpoly_poly_lem_152 := ArtinGaloisNs750.artin_galois_le_lem_2694 (D := Q.E) hOr zmodDef_76 hloc.le
      rw [hY, hloc, h_step_hyp_57148] at polynomial_rings_le_of_mvpoly_poly_lem_152
      have e1 : (t : ℝ) * (Q.E.sumDef_244 + Q.val_fld_6330) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.sumDef_244 + Q.val_fld_6330) := by
        rw [div_eq_iff (by rw [h_cont_hyp_32]; exact h_le_hyp_11646.ne'), htc, h_cont_hyp_32]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 h_le_hyp_4522
      linarith [h_step_hyp_46588, h_le_hyp_6118, h_le_hyp_11816]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ^ 2 - matrix_linear_mem_lem_2394 ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty ((ε / (1 - θ)) • S.zmodZmodDef Q.u') Q.IsArtinGaloisExistsPred100 := by
      rw [h_norm_hyp_50, h_step_hyp_61750, h_step_hyp_34948, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_6368, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_of_prime_lem]
      have h_eq_hyp_2388 : ((h_step_hyp_23626 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, h_step_hyp_61750]
        norm_cast
      have h_step_hyp_21340 : ((h_step_hyp_23626 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by
        rw [h_eq_hyp_2388]
        exact (div_le_self h_ne_zero_hyp_1696.le h_le_hyp_1520).trans h_le_hyp_11700
      have h_step_hyp_47996 := ArtinGaloisNs750.artin_galois_prop_lem_542 (D := Q.E) hOr Q.u' Q.val_fld_6248 _ h_step_hyp_21340
      rw [h_eq_hyp_2388] at h_step_hyp_47996
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2)) =
          g.β * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ^ 2 - g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ^ 2 -
              g.β * (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / (Q.E.cur.k * Q.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left h_step_hyp_47996 h_le_hyp_4522
      rw [e2] at this
      linarith
    have hg3 : tensorLiouvilleDef_126 (t • Q.D.CoreArithmeticNs2796 Q.D.Y) (S.zmodZmodDef Q.u') ≤ (t : ℝ) * (Q.E.sumDef_244 + Q.val_fld_6330) := by
      have h_lt_hyp_644 : tensorLiouvilleDef_126 (Q.D.CoreArithmeticNs2796 Q.D.Y) (S.zmodZmodDef Q.u') ≤ Q.E.sumDef_244 + Q.val_fld_6330 := by
        rw [convex_measure_eq_lem_500]
        exact ((S.artin_galois_eq_lem_10246 Q.val_fld_5578 Q.val_fld_68 Q.val_fld_6132 Q.val_fld_1846).2.1).trans_le Q.val_fld_3084
      rw [convex_measure_eq_lem_1146]
      exact mul_le_mul_of_nonneg_left h_lt_hyp_644 (NNReal.coe_nonneg t)
    have h_le_hyp_7930 : dist (Q.IsArtinGaloisExistsPred100.convex_measure_eq_lem_120 OnePoint.infty) (S.zmodZmodDef Q.u') ≤
        Q.E.artinGaloisDef_346 + √(2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / Q.E.cur.k) / Q.E.MatrixLinearNs2022.MatrixLinearNs298 := by
      rw [h_step_hyp_34948, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_120, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_of_prime_lem]
      exact ArtinGaloisNs750.artin_galois_le_lem_3070 (D := Q.E) hOr Q.u' Q.val_fld_6248
    have h_eq_hyp_1620 := AnalyticZeroFree.Field.PolynomialRingsNs2332.wittSubspaceDef_534 _ OnePoint.infty θ ε h_ne_zero_hyp_2022 h_le_hyp_10488 hε0 hg1 hg2 hg3 h_le_hyp_7930
    have h_eq_hyp_5806 := S.artin_galois_prop_lem_1314 Q.val_fld_5578 Q.val_fld_68 Q.val_fld_6132
    have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (t • Q.D.CoreArithmeticNs2796 Q.D.Y) (t • S.zmodZmodDef Q.coreArithmeticDef_1150) := h_eq_hyp_5806.smul t
    have hk : FilteredRingGrading.WittSubspacePointsNs4 (t • Q.D.CoreArithmeticNs2796 Q.D.Y) (t • S.zmodZmodDef Q.coreArithmeticDef_1150) (S.zmodZmodDef Q.u') :=
      FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 h_eq_hyp_5806 (S.artin_galois_eq_lem_10246 Q.val_fld_5578 Q.val_fld_68 Q.val_fld_6132 Q.val_fld_1846).1 t
    have hζ : norm_integral_eq_of_measurable_lem Q.IsArtinGaloisExistsPred100 ^ 2 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') ^ 2 + (norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [h_sum_mem_hyp_118]; exact h_le_hyp_6690
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have h_eq_hyp_4896 : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have h_le_hyp_2090 : Q.D.hi ≤ t₂ := by
      rw [h_eq_hyp_4896, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have h_le_hyp_10270 : (1 : ℝ) ≤ t₂ := h_le_hyp_2972.trans (Q.D.convex_measure_le_lem_1784.trans (Q.D.lo_le.trans h_le_hyp_2090))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [h_eq_hyp_4896]
      exact (div_le_self (NNReal.coe_nonneg t) h_le_hyp_9728).trans
        (h_step_hyp_60990.trans (mul_le_mul_of_nonneg_left hZT h_ne_zero_hyp_1696.le))
    have h_step_hyp_48522 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.sumDef_106 - Q.D.o) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (t • Q.D.CoreArithmeticNs2796 Q.D.Y) Q.artinGaloisDef_196 - Q.artinGaloisDef_196.matrix_linear_le_lem_12 := by
      rw [Q.core_arithmetic_ne_zero_lem_58.1, h_step_hyp_44974, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_6368, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.artin_galois_eq_of_prime_lem, ← ht₂]
      have hinf := ArtinGaloisNs750.artin_galois_le_lem_3584 (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_le_hyp_10270)
        h_le_hyp_2090 hT₂
      have := mul_le_mul_of_nonneg_left hinf h_le_hyp_12104
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.artin_galois_eq_lem_9952 Q.D.c₀
    have h_step_hyp_26934 : dist (Q.artinGaloisDef_196.convex_measure_eq_lem_120 (s₀ : OnePoint (PrimeZmodPrimeStruct p.1.P))) (S.zmodZmodDef (Q.xs Q.D.c₀)) ≤ Q.D.artinGaloisDef_346 := by
      rw [h_step_hyp_44974, AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs824.convex_measure_eq_lem_120, hs₀]
      exact ArtinGaloisNs750.artin_galois_prop_of_log_lem_6 (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
    have hβ' : -((t : ℝ) * (Q.D.sumDef_106 + Q.val_fld_6330)) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (t • S.zmodZmodDef Q.coreArithmeticDef_1150) := by
      have hkx := S.artin_galois_eq_lem_10246 Q.val_fld_5578 Q.val_fld_68 Q.val_fld_6132 Q.val_fld_1112
      have hsum := (FilteredRingGrading.ConvexMeasureNs186.polynomial_rings_iff_lem_330 h_eq_hyp_5806 (S.zmodZmodDef (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.sumDef_106 + Q.val_fld_6330) ≤ tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.coreArithmeticDef_1150) := by
        have := hkx.2.1
        have := Q.val_fld_3462
        linarith
      rw [convex_measure_eq_lem_5064]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.sumDef_106 + Q.val_fld_6330) = -((t : ℝ) * (Q.D.sumDef_106 + Q.val_fld_6330)) by ring]
    rw [sub_sub] at h_eq_hyp_1620
    have h_step_hyp_14074 : (ε : ℝ) * tensorLiouvilleDef_126 Q.IsArtinGaloisExistsPred100 Q.artinGaloisDef_196 ≤ ε * tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') +
        (t : ℝ) * (Q.D.sumDef_106 + Q.val_fld_6330) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.sumDef_106 - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (norm_integral_eq_of_measurable_lem (t • Q.D.CoreArithmeticNs2796 Q.D.Y) + ε * norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u')) +
        norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 * √((ε : ℝ) ^ 2 * ((norm_integral_eq_of_measurable_lem (S.zmodZmodDef Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (matrix_linear_mem_lem_2394 + norm_integral_eq_of_measurable_lem (t • Q.D.CoreArithmeticNs2796 Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330 / Q.E.cur.k) / Q.E.MatrixLinearNs2022.MatrixLinearNs298))) :=
      AnalyticZeroFree.Field.PolynomialRingsNs2332.swap _ OnePoint.infty (s₀ : OnePoint (PrimeZmodPrimeStruct p.1.P)) ε h_eq_hyp_3362 hk h_eq_hyp_1620 hζ
        Q.artin_galois_eq_lem_942.1 h_step_hyp_48522 h_step_hyp_26934 hβ'
    rw [convex_measure_eq_lem_6884] at h_step_hyp_14074
    have h_step_hyp_590 : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 = norm_integral_eq_of_measurable_lem Q.D.polynomialRingsDef_44 := h_step_hyp_45650
    have h_le_hyp_4592 : norm_integral_eq_of_measurable_lem Q.artinGaloisDef_196 ≤ 2 * Q.MvpolyPolyStruct30 := by rw [h_step_hyp_590]; exact h_le_hyp_1146
    have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (Q.D.CoreArithmeticNs2796 Q.D.Y) ^ 2 ≤ Q.MvpolyPolyStruct30 := Q.matrix_linear_eq_lem_3124.2
    have hnum := CoreArithmeticNs2602.core_arithmetic_prop_lem_1534 (Or := Q.E.witt_subspace_eq_lem_2268 Q.val_fld_6330) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      h_ne_zero_hyp_1696 h_le_hyp_11700 h_le_hyp_776 hT hθ₀ hX1 h_lt_hyp_1032 g.prop_fld_1322 Q.prop_fld_1314 (NNReal.coe_nonneg t) h_step_hyp_60990 h_le_hyp_12104 Q.pow_le.1 h_le_hyp_4522
      Q.pow_le.2 h_le_hyp_15048 (by linarith [h_lt_hyp_416]) h_lt_hyp_202 Q.sum_le_lem_802.2 core_arithmetic_exists_lem_758 rfl (convex_measure_eq_zero_lem_728 _) hny (convex_measure_eq_zero_lem_728 _) h_ne_zero_hyp_980
      (convex_measure_eq_zero_lem_728 _) h_le_hyp_4592 h_step_hyp_10716 h_step_hyp_46588
    have h_step_hyp_29500 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.sumDef_106 - Q.D.o) =
        (t : ℝ) * Q.D.sumDef_106 - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [h_eq_hyp_4896, h_step_hyp_48892, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * tensorLiouvilleDef_126 Q.IsArtinGaloisExistsPred100 Q.artinGaloisDef_196 ≤
        ε * (tensorLiouvilleDef_126 (S.zmodZmodDef (Q.xs Q.D.c₀)) (S.zmodZmodDef Q.u') + 100 * Q.MvpolyPolyStruct30 ^ 6 * (Q.val_fld_6330 + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [h_step_hyp_29500] at h_step_hyp_14074
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [convex_measure_eq_lem_500]
    exact h2

end ArtinDedekindLSeries.ArtinGaloisNs66
