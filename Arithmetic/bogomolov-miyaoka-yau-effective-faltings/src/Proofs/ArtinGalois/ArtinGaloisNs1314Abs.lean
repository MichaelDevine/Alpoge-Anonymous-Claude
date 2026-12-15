import Proofs.ArtinGalois.Data2ArtinGalois50
import Proofs.ArtinGalois.Data2DetMatrix20

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem IsAbsPropPred (h_step_hyp_25044 : ConvexMeasureNs1754) (h_step_hyp_14516 : PointBounds) (h_step_hyp_57932 : PolynomialRingsNs74) (h_step_hyp_56192 : IsFinPlaceFinrankExistsPred2) (mvpolyPolyDef_720 : IsArtinGaloisIffPred100) (h_step_hyp_5028 : IsFinrankLePred)
    (h_step_hyp_18744 : IsArtinGaloisEqPred412) : IsLogHeightDiscrFinrankExistsPred14 := by
  intro E _ _ _ T S K _ _ _ D N J f f₁ Z V y l hD h_step_hyp_54414 hf hV IsConvexMeasureExistsPred82 hfE h_step_hyp_36180 hP hFs
  obtain ⟨hna, matrix_linear_le_lem_250, mvpoly_poly_supp_mem_lem_114, -, diff_on_diff_exists_lem_8⟩ := h_step_hyp_5028 E T
  have hm : 2 ≤ S.m := hD.low.2.2.2
  have hmem : ∀ i, f i ∈ D.X.R S.m 0 := fun i => hf.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_hyp_2002 : ∀ i, D.f i ∈ D.X.R S.m 0 := fun i => hD.basis.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_hyp_4242 : ∀ i, f₁ i ∈ D.X.R 1 0 := fun i => hV.1.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_hyp_670 : ∀ i, D.f₁ i ∈ D.X.R 1 0 := fun i => hD.basis.2.2 ▸ Submodule.subset_span ⟨i, rfl⟩
  have hw : 0 < S.m := by omega
  have h_step_hyp_60142 := (h_step_hyp_57932 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.coreArithmeticDef_826.2.1 hD.measurableDef_6.2.1 hmem hf).2
    S.σ' D.f hD.basis.1 hD.unit.1
  have hN₁ := (h_step_hyp_57932 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.coreArithmeticDef_826.2.2 hD.measurableDef_6.2.2 h_mem_hyp_4242
    hV.1).2 S.σ₁ D.f₁ hD.basis.2 hD.unit.2
  have hPf := h_step_hyp_14516 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ D.f hw hD.coreArithmeticDef_826.2.1 hD.measurableDef_6.2.1 h_mem_hyp_2002
  have h_eq_hyp_7402 := h_step_hyp_14516 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ D.f₁ one_pos hD.coreArithmeticDef_826.2.2 hD.measurableDef_6.2.2 h_mem_hyp_670
  have hGf := h_step_hyp_18744 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L' S.m S.M' D.Q' _ f hw hD.coreArithmeticDef_826.2.1 hD.measurableDef_6.2.1 hmem
  have h_eq_hyp_3962 := h_step_hyp_18744 ArtinGaloisStruct462 K D.X S.s D.b hD.branch S.L₁ 1 S.M₁ D.Q₁ _ f₁ one_pos hD.coreArithmeticDef_826.2.2 hD.measurableDef_6.2.2 h_mem_hyp_4242
  have hvol : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin,
      D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 v + l v ≤ -Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det) := by
    intro v core_arithmetic_eq_lem_15176
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q' j).val D.X.x) S.m j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (hPf.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_step_hyp_25044 ArtinGaloisStruct462 (Fin S.M') _ (val_prod_le_lem D.Q' D.f)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < detProdDef v (val_prod_le_lem D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      hR.2.2.2.2 (hPf.1 hD.basis.1.1) hwt
    have diff_det_eq_of_matrix_lem_6 : 0 < v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det := v.pos h_step_hyp_60142.1
    have e : detProdDef v (val_prod_le_lem D.Q' f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) =
        detProdDef v ((val_prod_le_lem D.Q' f).submatrix id S.σ' * val_prod_le_lem D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) :=
      congrArg (fun A => detProdDef v A (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) h_step_hyp_60142.2.1
    have hg : IsWittSubspaceEqPred1374 v D.X D.b S.L' S.m f ≤ Real.exp (-l v) := by
      unfold IsWittSubspaceEqPred1374
      refine Real.iSup_le (fun Q => ?_) (Real.exp_pos _).le
      have h1 := hP.convex_measure_eq_lem_7024 v core_arithmetic_eq_lem_15176 Q.1 (fun j => (Q.2 j).1)
      calc wittSubspaceDef_946 v D.X D.b S.m f Q.1 = Real.exp (-l v) * (Real.exp (l v) * wittSubspaceDef_946 v D.X D.b S.m f Q.1) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-l v) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-l v) := mul_one _
    have hM : v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det *
        detProdDef v (val_prod_le_lem D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m) ≤ Real.exp (-l v) := by
      rw [← hR.1, ← e, ← hGf v]; exact hg
    have hl := Real.log_le_log (mul_pos diff_det_eq_of_matrix_lem_6 hpos) hM
    rw [Real.log_mul diff_det_eq_of_matrix_lem_6.ne' hpos.ne', Real.log_exp] at hl
    have ev : D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 v = Real.log (detProdDef v (val_prod_le_lem D.Q' D.f) (wt v D.b (fun j => (D.Q' j).val D.X.x) S.m)) := rfl
    linarith
  have h_step_hyp_25402 : ∀ v : AbsoluteValue ArtinGaloisStruct462 ℝ, Real.log (IsWittSubspaceEqPred1374 v D.X D.b S.L₁ 1 f₁) =
      Real.log (v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det) + D.abelian_heights_le_lem_14.logDef_36 v := by
    intro v
    have hwt : ∀ j, 0 < wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1 j := fun j => by
      obtain ⟨c, hc0, hc⟩ := (h_eq_hyp_7402.2.2 v).1 j
      rw [hc]; exact v.pos hc0
    have hR := (h_step_hyp_25044 ArtinGaloisStruct462 (Fin S.M₁) _ (val_prod_le_lem D.Q₁ D.f₁)).2 v _ (fun j => (hwt j).le)
    have hpos : 0 < detProdDef v (val_prod_le_lem D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      hR.2.2.2.2 (h_eq_hyp_7402.1 hD.basis.2.1) hwt
    have diff_det_eq_of_matrix_lem_6 : 0 < v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det := v.pos hN₁.1
    have e : detProdDef v (val_prod_le_lem D.Q₁ f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) =
        detProdDef v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁ * val_prod_le_lem D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1) :=
      congrArg (fun A => detProdDef v A (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) hN₁.2.1
    have ev : D.abelian_heights_le_lem_14.logDef_36 v = Real.log (detProdDef v (val_prod_le_lem D.Q₁ D.f₁) (wt v D.b (fun j => (D.Q₁ j).val D.X.x) 1)) := rfl
    rw [h_eq_hyp_3962 v, e, hR.1, Real.log_mul diff_det_eq_of_matrix_lem_6.ne' hpos.ne', ev]
  have hg2 : (0 : ℝ) ≤ 2 * S.g - 2 := by
    have h := hD.low.1
    have : (2 : ℝ) ≤ S.g := by exact_mod_cast h
    linarith
  have h_tendsto_hyp_12 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.abelian_heights_le_lem_14.artinGaloisDef_808 J v ≤ y v := by
    rintro v (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact (min_le_left _ _).trans (hP.inf w)
    · rcases hP.fin w with h | ⟨hN!, ν, κ, θ, hθ, hc, ht, hy⟩
      · exact (min_le_left _ _).trans h
      · have hL := artin_galois_eq_lem_8 (hna w) h_step_hyp_54414 hN!
        obtain ⟨-, -, -, h4⟩ := h_step_hyp_56192 S ArtinGaloisStruct462 K D hD (T.fin w) (hna w) hL ν κ.ν
        obtain ⟨hδ, h_step_hyp_27092⟩ := h4 θ hθ hc
        obtain ⟨t1, t2⟩ := mvpolyPolyDef_720 S ArtinGaloisStruct462 K D hD (T.fin w) ν κ.ν κ.m
        refine (min_le_right _ _).trans ((ciInf_le (Finite.bddBelow_range _) (ν, κ)).trans ?_)
        have e : D.abelian_heights_le_lem_14.artinGaloisDef_322 J (T.fin w) (ν, κ) = (2 * S.g - 2) * (max ((D.abelianHeightsDef_4 ν).matrixLinearDef_20 (T.fin w) κ.ν)
          (artin_galois_exists_lem_16 (T.fin w) D.b D.u 1 - κ.α * tau_2 (T.fin w) (D.q ν)) + artin_galois_exists_lem_16 (T.fin w) D.b D.u S.r -
            artin_galois_exists_lem_16 (T.fin w) D.b D.u 1) + 3 * κ.z * tau_2 (T.fin w) (D.q ν) + S.A * ((D.abelianHeightsDef_4 ν).delta (T.fin w)
              (wt (T.fin w) D.b D.abelian_heights_le_lem_14.ξ) + (D.abelianHeightsDef_4 ν).IsConvexMeasureLePred100 (T.fin w) κ.ν κ.m) := rfl
        rw [e, hδ, le_antisymm ((t2 0 le_rfl).mpr ht) t1]
        linarith [mul_le_mul_of_nonneg_left
          (max_le_max_right (artin_galois_exists_lem_16 (T.fin w) D.b D.u 1 - κ.α * tau_2 (T.fin w) (D.q ν)) h_step_hyp_27092) hg2]
  have core_arithmetic_prop_lem_3428 : (0 : ℝ) ≤ S.m * (S.m - 1) / 2 := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ S.m * (S.m - 1) := by nlinarith
    linarith
  have h_dvd_hyp_248 : ArtinGaloisNs846 E ((val_prod_le_lem D.Q' f).submatrix id S.σ').det := det_prop_of_matrix_lem_20 _ fun i j => hfE i (S.σ' j)
  have hd₁ : ArtinGaloisNs846 E ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det := det_prop_of_matrix_lem_20 _ fun i j => h_step_hyp_36180 i (S.σ₁ j)
  have h_log_le_hyp_124 := diff_on_diff_exists_lem_8 _ h_dvd_hyp_248
  have hl₁ := diff_on_diff_exists_lem_8 _ hd₁
  have h_step_hyp_38376 := hV.2 E T IsConvexMeasureExistsPred82
  have hA1 : mvpolyPolyDef_48 T (fun v => -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det)) ∧
      T.matrix_linear_eq_lem_60 (fun v => -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det)) =
        -1 * T.matrix_linear_eq_lem_60 (fun v => Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det)) := mvpoly_poly_supp_mem_lem_114 _ (-1) h_log_le_hyp_124.1
  have h_le_hyp_668 := matrix_linear_le_lem_250 (fun v => Real.log (v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det))
    (fun v => -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det)) hl₁.1 hA1.1
  have h_le_hyp_13582 := matrix_linear_le_lem_250 (fun v => -Real.log (IsWittSubspaceEqPred1374 v D.X D.b S.L₁ 1 f₁))
    (fun v => Real.log (v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det)) h_step_hyp_38376.1 h_le_hyp_668.1
  have hY : mvpolyPolyDef_48 T (fun v => S.m * (S.m - 1) / 2 * y v) ∧
      T.matrix_linear_eq_lem_60 (fun v => S.m * (S.m - 1) / 2 * y v) = S.m * (S.m - 1) / 2 * T.matrix_linear_eq_lem_60 y := mvpoly_poly_supp_mem_lem_114 y _ hP.fs.1
  have h_eq_hyp_1778 := matrix_linear_le_lem_250 (fun v => S.m * (S.m - 1) / 2 * y v)
    (fun v => -Real.log (IsWittSubspaceEqPred1374 v D.X D.b S.L₁ 1 f₁) + (Real.log (v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det) +
      -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det))) hY.1 h_le_hyp_13582.1
  have hG := matrix_linear_le_lem_250 (fun v => D.abelian_heights_le_lem_14.artinGaloisDef_1260 J v) l hFs hP.fs.2
  have matrix_linear_exists_lem_288 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, D.abelian_heights_le_lem_14.artinGaloisDef_1260 J v + l v ≤
      S.m * (S.m - 1) / 2 * y v + (-Real.log (IsWittSubspaceEqPred1374 v D.X D.b S.L₁ 1 f₁) +
        (Real.log (v ((val_prod_le_lem D.Q₁ f₁).submatrix id S.σ₁).det) +
          -1 * Real.log (v ((val_prod_le_lem D.Q' f).submatrix id S.σ').det))) := by
    intro v core_arithmetic_eq_lem_15176
    have eg : D.abelian_heights_le_lem_14.artinGaloisDef_1260 J v = S.m * (S.m - 1) / 2 * D.abelian_heights_le_lem_14.artinGaloisDef_808 J v + D.abelian_heights_le_lem_14.convex_measure_eq_lem_7024 v - D.abelian_heights_le_lem_14.logDef_36 v := rfl
    have h1 := hvol v core_arithmetic_eq_lem_15176
    have h2 := h_step_hyp_25402 v
    have h3 := mul_le_mul_of_nonneg_left (h_tendsto_hyp_12 v core_arithmetic_eq_lem_15176) core_arithmetic_prop_lem_3428
    linarith
  have hcmp := (matrix_linear_le_lem_250 _ _ hG.1 h_eq_hyp_1778.1).2.2 0 (fun v => by rw [add_zero]; exact matrix_linear_exists_lem_288 _ (.inl ⟨v, rfl⟩))
    (fun v => matrix_linear_exists_lem_288 _ (.inr ⟨v, rfl⟩))
  linarith [hG.2.1, h_eq_hyp_1778.2.1, h_le_hyp_13582.2.1, h_le_hyp_668.2.1, hY.2, hA1.2, h_log_le_hyp_124.2, hl₁.2, h_step_hyp_38376.2]

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
