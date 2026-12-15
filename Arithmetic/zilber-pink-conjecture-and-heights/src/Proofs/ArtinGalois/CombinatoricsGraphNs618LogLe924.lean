module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs2332WittSubspace534
public import Proofs.CoreArithmetic.PolynomialRingsNs2332Swap
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.CoreArithmetic.CoreArithmeticNs2946ArtinGaloisLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2380CoreArithmetic1766

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs576

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem log_le_lem_924 (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  CoreArithmeticNs2946.log_le_lem_1112 (by rw [S.T_eq]; exact CoreArithmeticNs2946.artin_galois_le_lem_1846 S.prop_fld_1224) (NumberField.house_nonneg _)
    (S.D.inf_place_exp_le_lem_6 v)

theorem artin_galois_le_lem_1746 : norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 ^ 2 ≤ S.artinGaloisDef_908 + S.val_fld_3224 ^ (-200 : ℤ) := by
  obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := S.prop_fld_620 S.D.c₀
  have h1 := S.D.artin_galois_le_of_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (log_le_lem_924 S S.D.c₀) V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
  have h2 := CoreArithmeticNs2946.core_arithmetic_le_lem_6666 S.prop_fld_1224 (convex_measure_eq_zero_lem_728 _) S.artin_galois_le_lem_128
  rw [S.T_eq] at h1
  simp only [ArtinGaloisNs1760.artinGaloisDef_908, ArtinGaloisNs1760.Φ]
  linarith

end ArtinGaloisNs576

namespace ArtinGaloisNs1760

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

theorem artin_galois_prop_lem_504 (hτ : S.E.MatrixLinearNs2022.τ = S.D.MatrixLinearNs2022.τ) (IsFinrankExistsPred28 HI : ℝ≥0) (h_step_hyp_52242 : (IsFinrankExistsPred28 : ℝ) ≤ S.D.lo)
    (h_le_hyp_10156 : (IsFinrankExistsPred28 : ℝ) ≤ g.β * S.val_fld_3224 ^ 2) (h_le_hyp_4914 : 1 ≤ HI) (h_le_hyp_2996 : S.D.hi ≤ HI)
    (h_step_hyp_358 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.IsArtinGaloisLePred80 S.D.polynomialRingsDef_44 IsFinrankExistsPred28 HI S.D.mvpolyPolyProdDef_8 S.D.sumDef_106 := by
  have hβ := g.val_fld_5168
  have hT := S.prop_fld_1224
  have val_fld_2864 : 0 < S.val_fld_3224 := by linarith
  have matrix_linear_exists_lem_288 : ∀ v, S.E.IsConvexMeasureExistsPred2 v = S.D.IsConvexMeasureExistsPred2 v := by
    intro v; simp only [ArtinGaloisNs750.IsConvexMeasureExistsPred2, hτ, S.val_fld_4746]
  have h_step_hyp_14060 : ∀ v, S.E.zmodDef_102 v = S.D.zmodDef_102 v := by
    intro v; simp only [ArtinGaloisNs750.zmodDef_102, S.X_eq, S.val_fld_4746, S.witt_subspace_eq_lem_2884]
  have ho : S.D.o ≤ S.artinGaloisDef_392 := by
    simp only [ArtinGaloisNs750.o, ArtinGaloisNs1760.artinGaloisDef_392]; rw [S.T_eq]; exact CoreArithmeticNs2946.core_arithmetic_le_lem_2186 hT hβ.le
  have h_le_hyp_1724 : 0 ≤ S.D.o := by simp only [ArtinGaloisNs750.o]; have := sc.T; positivity
  unfold ArtinGaloisNs1760.IsArtinGaloisLePred80
  refine ⟨S.D.convex_measure_eq_lem_2858, ArtinGaloisNs576.artin_galois_le_lem_1746 S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.artin_galois_le_lem_3584 HI h_le_hyp_4914 h_le_hyp_2996 h_step_hyp_358
    rw [S.witt_subspace_eq_lem_2884]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.artin_galois_le_lem_948 v IsFinrankExistsPred28 h_step_hyp_52242
    rw [matrix_linear_exists_lem_288 v, h_step_hyp_14060 v, S.val_fld_5640]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := S.prop_fld_620 v
    have h_step_hyp_60002 : ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) = S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 := by
      simp only [ArtinGaloisNs1760.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg val_fld_2864.le _)]
    have h_le_hyp_4370 : ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) ≤ g.β := by
      rw [h_step_hyp_60002]; exact CoreArithmeticNs2946.core_arithmetic_le_lem_4416 hT hβ.le IsFinrankExistsPred28.2 h_le_hyp_10156
    have h_le_hyp_11076 : ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) ≤ S.D.MatrixLinearNs2022.MatrixLinearNs298 := by rw [S.val_fld_2194]; exact h_le_hyp_4370
    have h1 := S.D.artin_galois_prop_of_log_lem_12 (S.D.ul v) (S.D.off v) (ArtinGaloisNs576.log_le_lem_924 S v) v rfl V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702 (S.δ * IsFinrankExistsPred28) h_le_hyp_11076
    rw [matrix_linear_exists_lem_288 v]
    refine le_trans ?_ h1
    rw [S.artin_galois_eq_lem_6740 v, S.T_eq]
    have h2 := CoreArithmeticNs2946.sqrt_prop_of_abs_lem hT (NNReal.coe_nonneg _) h_le_hyp_4370 (convex_measure_eq_zero_lem_728 _) S.artin_galois_le_lem_128
    simp only [ArtinGaloisNs1760.artinGaloisDef_908, ArtinGaloisNs1760.Φ, ArtinGaloisNs1760.artinGaloisDef_392]
    linarith
  · have h1 := S.D.artin_galois_le_lem_2224 S.B S.hB
    have h_lt_hyp_1806 : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right h_step_hyp_358 (div_nonneg h_le_hyp_1724 hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_1806
    linarith

set_option maxHeartbeats 800000 in
theorem artin_galois_le_of_exp_lem_12 (hτ : S.E.MatrixLinearNs2022.τ = S.D.MatrixLinearNs2022.τ) (hη : S.val_fld_3224⁻¹ ≤ g.η) (h_le_hyp_6070 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (h_le_hyp_10488 : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (h_eq_hyp_8224 : S.E.lo ≤ g.β * S.val_fld_3224 ^ 3) :
    tensorLiouvilleDef_126 S.E.polynomialRingsDef_44 S.D.polynomialRingsDef_44 ≤ tensorLiouvilleDef_126 (S.Φ S.D.c₀) (w.primeDef_126 p S.u') + S.val_fld_3224 ^ (-31 : ℤ) := by
  have hβ := g.val_fld_5168
  have hT := S.prop_fld_1224
  have val_fld_2864 : 0 < S.val_fld_3224 := by linarith
  have h_lt_hyp_1032 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr val_fld_2864) hη
  have h_le_hyp_15048 : 0 ≤ S.E.lo := le_trans hβ.le S.E.convex_measure_le_lem_1784
  have h_le_hyp_11646 : 0 < Real.exp (-g.η) := Real.exp_pos _
  have h_not_hyp_54 : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, h_cont_hyp_32⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_le_hyp_11646.le⟩, rfl⟩
  obtain ⟨zmodDef_76, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, h_le_hyp_15048⟩, rfl⟩
  obtain ⟨h_step_hyp_23626, h_step_hyp_61750⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have h_ne_zero_hyp_2022 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_hyp_32]; exact h_le_hyp_11646
  have h_lt_hyp_768 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_cont_hyp_32, NNReal.coe_one]; exact h_not_hyp_54
  have h_deriv_norm_le_hyp_2 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_lt_hyp_768
  have h_lt_hyp_1786 : 0 < h_step_hyp_23626 := by rw [← NNReal.coe_pos, h_step_hyp_61750]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * zmodDef_76 := ⟨_, rfl⟩
  obtain ⟨ε, h_deriv_coeff_eq_hyp_2⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * h_step_hyp_23626 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [h_deriv_coeff_eq_hyp_2]; exact mul_pos h_deriv_norm_le_hyp_2 h_lt_hyp_1786
  have hc : ε / (1 - θ) = h_step_hyp_23626 := by rw [h_deriv_coeff_eq_hyp_2, mul_div_cancel_left₀ _ h_deriv_norm_le_hyp_2.ne']
  have h_step_hyp_10716 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [h_deriv_coeff_eq_hyp_2, NNReal.coe_mul, NNReal.coe_sub h_lt_hyp_768.le, NNReal.coe_one, h_cont_hyp_32, h_step_hyp_61750]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, h_cont_hyp_32, hloc]
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have h_le_hyp_8578 : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.val_fld_3224 ^ 3 := h_le_hyp_8578.trans h_eq_hyp_8224
  have val_fld_5644 : g.β * S.val_fld_3224 ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, h_diff_hyp_104⟩ : ∃ F, F = S.D.CoreArithmeticNs2796 S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, h_step_hyp_37684⟩ : ∃ y, y = w.primeDef_126 p S.u' := ⟨_, rfl⟩
  have hEF : S.E.CoreArithmeticNs2796 S.E.Y = F := by rw [h_diff_hyp_104, S.witt_subspace_eq_lem_2884]
  have hOr := S.artin_galois_le_lem_130
  obtain ⟨Or, h_eq_hyp_2228⟩ : ∃ Or, Or = S.E.witt_subspace_eq_lem_2268 (6 * S.E.artinGaloisDef_346 * √sc.T) := ⟨_, rfl⟩
  rw [← h_eq_hyp_2228] at hOr
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have h_measurable_hyp_14 := S.E.MatrixLinearNs2022.prop_fld_398
  have h_le_hyp_13260 : 0 < S.E.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ h_measurable_hyp_14
  have h_le_hyp_5170 : 0 < sc.T := by rw [S.T_eq]; positivity
  have h_le_hyp_12116 : 0 ≤ Or := by
    rw [h_eq_hyp_2228]; simp only [ArtinGaloisNs750.witt_subspace_eq_lem_2268, ArtinGaloisNs750.artinGaloisDef_346]; positivity
  have h_le_hyp_9256 := S.prop_fld_1604
  have hny := convex_measure_eq_zero_lem_728 y
  have h_step_hyp_57148 : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have h_step_hyp_25372 : S.E.artinGaloisDef_346 = 4 * sc.T ^ (-9 : ℤ) := rfl
  have h_step_hyp_20706 : S.D.artinGaloisDef_346 = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨h_step_hyp_17594, h_le_hyp_10586⟩ : ∃ h_step_hyp_17594 : ℝ, h_step_hyp_17594 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.MatrixLinearNs2022.MatrixLinearNs298) +
      S.E.lo * S.matrix_linear_eq_lem_3834 + g.β * (norm_integral_eq_of_measurable_lem y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) := ⟨_, rfl⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := S.E.artin_galois_le_lem_2694 hOr zmodDef_76 hloc.le
  rw [hEF] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have supp_deg_mem_lem : θ⁻¹ • (t • F) = zmodDef_76 • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ h_ne_zero_hyp_2022.ne']
  have hg1 : (t : ℝ) * (S.E.sumDef_244 + S.matrix_linear_eq_lem_3834) / θ - h_step_hyp_17594 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (θ⁻¹ • (t • F)) S.E.polynomialRingsDef_44 := by
    rw [supp_deg_mem_lem]
    refine le_trans ?_ polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_ne_zero_hyp_1202 : (θ : ℝ) ≠ 0 := by rw [h_cont_hyp_32]; exact h_le_hyp_11646.ne'
    have e1 : (t : ℝ) * (S.E.sumDef_244 + S.matrix_linear_eq_lem_3834) / θ = zmodDef_76 * (S.E.sumDef_244 + S.matrix_linear_eq_lem_3834) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (norm_integral_eq_of_measurable_lem y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.MatrixLinearNs2022.MatrixLinearNs298 ^ 2) := by positivity
    rw [h_le_hyp_10586, ← h_step_hyp_57148]
    nlinarith
  have h_step_hyp_47996 := S.E.artin_galois_prop_lem_542 hOr S.u' S.val_fld_6248 (ε / (1 - θ)) (by rw [hc, h_step_hyp_61750]; exact h_measurable_hyp_14)
  rw [← h_step_hyp_37684] at h_step_hyp_47996
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem y ^ 2 - h_step_hyp_17594 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty ((ε / (1 - θ)) • y) S.E.polynomialRingsDef_44 := by
    refine le_trans ?_ h_step_hyp_47996
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, h_step_hyp_61750]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.MatrixLinearNs2022.MatrixLinearNs298) := by positivity
    have : 0 ≤ S.E.lo * S.matrix_linear_eq_lem_3834 := mul_nonneg h_le_hyp_15048 h_le_hyp_9256
    rw [h_le_hyp_10586]
    linarith
  have hg3 : tensorLiouvilleDef_126 (t • F) y ≤ (t : ℝ) * (S.E.sumDef_244 + S.matrix_linear_eq_lem_3834) := by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500, h_step_hyp_37684, h_diff_hyp_104]
    exact mul_le_mul_of_nonneg_left S.artin_galois_le_lem_3632 matrix_linear_exists_lem_1318
  have h_eq_hyp_6810 := S.E.artin_galois_le_lem_3070 hOr S.u' S.val_fld_6248
  rw [← h_step_hyp_37684] at h_eq_hyp_6810
  have h_eq_hyp_1620 := AnalyticZeroFree.Field.PolynomialRingsNs2332.wittSubspaceDef_534 _ OnePoint.infty θ ε h_ne_zero_hyp_2022 h_lt_hyp_768 hε0 hg1 hg2 hg3 h_eq_hyp_6810
  have h_step_hyp_51948 : F = w.primeDef_126 p (S.matrixDef_280.top w.W) := by
    rw [artin_galois_eq_lem_4882, h_diff_hyp_104]; exact S.val_fld_1154.top.symm
  have h_eq_hyp_5806 : FilteredRingGrading.ConvexMeasureShiftNs (w.primeDef_126 p (S.matrixDef_280.top w.W)) (w.primeDef_126 p (S.matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) := by
    have h := artin_galois_prop_lem_448 w.toConvexMeasureReductionNs p S.matrixDef_280 1
    rwa [one_smul, one_smul] at h
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (t • F) (t • w.primeDef_126 p (S.matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) := by
    rw [h_step_hyp_51948]; exact h_eq_hyp_5806.smul t
  have hk : FilteredRingGrading.WittSubspacePointsNs4 (t • F) (t • w.primeDef_126 p (S.matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) y := by
    rw [h_step_hyp_51948, h_step_hyp_37684]; exact FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 h_eq_hyp_5806 S.prop_fld_1750 t
  have hζ := S.E.artin_galois_le_lem_62 S.u' S.val_fld_6248
  rw [← h_step_hyp_37684] at hζ
  have h_step_hyp_48522 := S.D.artin_galois_le_lem_3584 t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact h_le_hyp_10488)
    (by rw [htc]; exact hθ) (htT.trans val_fld_5644)
  rw [← h_diff_hyp_104] at h_step_hyp_48522
  obtain ⟨V₀, h_step_hyp_53970, hpr, matrix_linear_mem_lem_1702⟩ := S.prop_fld_620 S.D.c₀
  have h_step_hyp_26934 := S.D.artin_galois_prop_of_log_lem_6 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (ArtinGaloisNs576.log_le_lem_924 S S.D.c₀) S.D.c₀ rfl V₀ h_step_hyp_53970 hpr _ matrix_linear_mem_lem_1702
  have hβ' : -((t : ℝ) * (S.D.sumDef_106 + S.matrix_linear_eq_lem_3834)) ≤ tensorLiouvilleDef_126 (S.Φ S.D.c₀) (t • w.primeDef_126 p (S.matrixDef_280.mvpoly_poly_eq_lem_14 w.W)) := by
    rw [convex_measure_eq_lem_5064]
    have h := mul_le_mul_of_nonneg_left S.negY matrix_linear_exists_lem_1318
    unfold ArtinGaloisNs1760.Φ
    linarith
  rw [sub_sub] at h_eq_hyp_1620
  have h_step_hyp_14074 := AnalyticZeroFree.Field.PolynomialRingsNs2332.swap _ OnePoint.infty (S.D.IsConvexMeasureExistsPred2 S.D.c₀) ε h_eq_hyp_3362 hk h_eq_hyp_1620 hζ S.D.convex_measure_eq_lem_2858 h_step_hyp_48522 h_step_hyp_26934 hβ'
  have hω : norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 ^ 2 ≤ S.val_fld_3224 ^ 6 + 1 := by
    have h1 := ArtinGaloisNs576.artin_galois_le_lem_1746 S
    have h2 : S.val_fld_3224 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.artinGaloisDef_908 ≤ S.val_fld_3224 ^ 6 := S.artin_galois_le_lem_128
    linarith
  have h_step_hyp_58622 : g.β / (2 * S.val_fld_3224) ≤ ε := by rw [h_step_hyp_10716]; exact exp_le_lem_28 val_fld_2864 hη h_le_hyp_6070 hβ.le
  have h_norm_hyp_50 : (ε : ℝ) ≤ g.β := by rw [h_step_hyp_10716]; nlinarith
  have hnum := CoreArithmeticNs2380.core_arithmetic_prop_lem_1766 (T := sc.T) (MatrixLinearNs298 := S.E.MatrixLinearNs2022.MatrixLinearNs298) (k := S.E.cur.k) (lo := S.E.lo) (matrix_linear_eq_lem_3834 := S.matrix_linear_eq_lem_3834)
    (ny := norm_integral_eq_of_measurable_lem y) (h_step_hyp_52440 := norm_integral_eq_of_measurable_lem F) (h_norm_hyp_24 := norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44) (Or := Or) hT S.T_eq hβ h_measurable_hyp_14 core_arithmetic_exists_lem_758
    (by rw [h_eq_hyp_2228]; rfl) h_step_hyp_58622 h_norm_hyp_50 matrix_linear_exists_lem_1318 htT h_le_hyp_15048 h_eq_hyp_8224 h_le_hyp_9256 S.prop_fld_2132 hny (by rw [h_step_hyp_37684]; exact S.artin_galois_le_lem_2656)
    (convex_measure_eq_zero_lem_728 _) (by rw [h_diff_hyp_104]; exact S.artin_galois_le_lem_2530) (convex_measure_eq_zero_lem_728 _) hω
  rw [convex_measure_eq_lem_6884] at h_step_hyp_14074
  rw [← h_le_hyp_10586] at hnum
  rw [h_step_hyp_20706, h_step_hyp_25372] at h_step_hyp_14074
  have h_eq_hyp_5742 : (ε : ℝ) * tensorLiouvilleDef_126 S.E.polynomialRingsDef_44 S.D.polynomialRingsDef_44 ≤ ε * tensorLiouvilleDef_126 (w.primeDef_126 p (S.xs S.D.c₀)) y + t * (S.D.sumDef_106 + S.matrix_linear_eq_lem_3834) -
      (t * S.D.sumDef_106 - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * norm_integral_eq_of_measurable_lem F + ε * norm_integral_eq_of_measurable_lem y) +
      norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 * √((ε : ℝ) ^ 2 * ((norm_integral_eq_of_measurable_lem y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (h_step_hyp_17594 + t * norm_integral_eq_of_measurable_lem F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.MatrixLinearNs2022.MatrixLinearNs298))) := h_step_hyp_14074
  have hfin : (ε : ℝ) * tensorLiouvilleDef_126 S.E.polynomialRingsDef_44 S.D.polynomialRingsDef_44 ≤ ε * (tensorLiouvilleDef_126 (S.Φ S.D.c₀) y + S.val_fld_3224 ^ (-31 : ℤ)) := by
    clear * - h_eq_hyp_5742 hnum
    unfold ArtinGaloisNs1760.Φ
    linarith
  rw [← h_step_hyp_37684]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end ArtinGaloisNs1760

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
