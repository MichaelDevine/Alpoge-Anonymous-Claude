module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ArtinGalois.SchemesCurvesNs564ConvexMeasureEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2538
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_sum_ne_zero_lem (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : towerBound → convexMeasureDef_696 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.ArtinGaloisStruct502 f n m F Λ → f a τ i ≠ 0 →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.artinGaloisDef_610 * ∑ j ∈ Finset.range (f a τ i), E.artinGaloisDef_1208 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i)) (E.artinGaloisDef_298 i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q X)
          (E.S.nu_2 (E.prodDef_2 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := convex_measure_eq_lem_1400 hH k
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_806 hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_lt_hyp_980 : i + E.m₁ < E.CoreArithmeticNs2718 := hI.prop_fld_2128 a τ i matrix_eq_lem_2288
  have h_step_hyp_53404 : i < E.CoreArithmeticNs2718 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_step_hyp_53404⟩
  have hV : E.IsLogExpLePred8 (τ, i) ∈ E.IsSumProdNeZeroPred := by
    unfold IsSumProdNeZeroPred
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sumDef_508 f τ' j ≠ 0 → j + E.m₁ < E.CoreArithmeticNs2718 := by
    intro τ' j h
    unfold sumDef_508 at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.prop_fld_2128 b τ' j hb
  have h_step_hyp_50318 : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ val_fld_588 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_prod_hyp_2 : f a τ i ≤ sumDef_508 f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have h_mem_hyp_1680 : f a τ i ≤ F := by
    calc f a τ i ≤ sumDef_508 f τ i := h_prod_hyp_2
      _ ≤ E.sumDef_312 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i)) := by
          unfold sumDef_312
          have matrix_linear_eq_zero_lem_508 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.IsLogExpLePred8 x = E.IsLogExpLePred8 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDef_508 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) matrix_linear_eq_zero_lem_508
      _ ≤ F := hI.sum_le_of_log_lem _
  have h_eq_hyp_3992 : 1 ≤ m := le_trans hI.core_arithmetic_le_lem_838 hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.artin_galois_lt_lem_254 (τ, i) h_step_hyp_53404
  set d := f a τ i with hd
  set V := E.IsLogExpLePred8 (τ, i) with h_step_hyp_56340
  let v : ConvexMeasureNs1294 L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have h_step_hyp_3440 : E.convex_measure_ne_zero_lem_166 v = E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i d) := by
    funext τ' k μ
    unfold convex_measure_ne_zero_lem_166 IsSubmoduleIffPred artinGaloisDef_1080
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have matrix_linear_eq_lem_7668 : ∀ τ' j, artinGaloisDef_1080 τ i d τ' j ≤ m := by
    intro τ' j
    unfold artinGaloisDef_1080
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, artinGaloisDef_1080 τ i d τ' j ≤ sumDef_508 f τ' j := by
    intro τ' j
    unfold artinGaloisDef_1080
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact h_prod_hyp_2
    · exact Nat.zero_le _
  have h_eq_hyp_5914 : E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 v) q := by
    rw [h_step_hyp_3440]; exact E.artin_galois_prop_lem_2568 _ matrix_linear_eq_lem_7668 h_eq_hyp_3992 hI.combinatorics_graph_le_lem_680 hI.prop_fld_72 h_step_hyp_14174
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_45158 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.prop_fld_1832
    calc (F : ℝ) ≤ E.Z := this.trans hI.prop_fld_72
      _ ≤ E.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_mem_hyp_2456 : E.ArtinGaloisNs1166 m F (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 v) :=
    h₂ E h_step_hyp_29610 m F v (artinGaloisDef_1080 τ i d) h_eq_hyp_3992 hI.prop_fld_72 hI.combinatorics_graph_le_lem_680 h_step_hyp_45158 matrix_linear_eq_lem_7668 h_eq_hyp_5914.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun h_step_hyp_3440 τ') j) μ)) (fun V' => (E.artin_galois_le_lem_376 hpc V').trans (hI.sum_le_of_log_lem V'))
  obtain ⟨hanti, -⟩ := E.artin_galois_le_lem_1994 (sumDef_508 f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.val_fld_5168.le (le_trans (by norm_num) val_fld_588))
  have h_step_hyp_2640 : ∀ j, E.artinGaloisDef_1282 (sumDef_508 f) V j ≤ E.g.β * E.Z := fun j =>
    (E.artin_galois_le_lem_390 hI hV j).trans (hA ▸ hI.prop_fld_646)
  have h_le_hyp_11494 : ∀ j, F ≤ j → E.artinGaloisDef_1282 (sumDef_508 f) V j = 0 := fun j hj =>
    E.artin_galois_eq_zero_lem_712 (sumDef_508 f) hV ((hI.sum_le_of_log_lem V).trans hj)
  have h_inj_hyp_240 : E.IsArtinGaloisLtPred58 (sumDef_508 f) V (E.artinGaloisDef_298 i) ≠ 0 := by
    unfold IsArtinGaloisLtPred58
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero matrix_eq_lem_2288) h_prod_hyp_2)
  obtain ⟨h_le_hyp_12688, hα0, h_step_hyp_8480⟩ := E.artin_galois_eq_zero_lem_32 (sumDef_508 f) hf h_step_hyp_50318 hV hnum h_inj_hyp_240
  rw [hpo] at h_step_hyp_8480
  have hc := h₁ E h_step_hyp_23638 m m F q (E.artinGaloisDef_1282 (sumDef_508 f) V) (E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i)) τ i v X h_eq_hyp_3992
    le_rfl hI.prop_fld_1832 hI.prop_fld_72 hI.combinatorics_graph_le_lem_680 h_step_hyp_53404 hanti h_step_hyp_2640 h_le_hyp_11494
    (fun j hj => hα0 j ((hI.sum_le_of_log_lem V).trans hj)) h_le_hyp_12688 h_step_hyp_8480 h_eq_hyp_5914 h_mem_hyp_2456 (E.artin_galois_eq_lem_1920 h_step_hyp_59220) h_le_hyp_1200 hX
  have hsum : ∑ j ∈ Finset.range F, E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ h_mem_hyp_1680]
    have e1 : ∑ j ∈ Finset.range d, E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.artinGaloisDef_1208 (sumDef_508 f) V (E.artinGaloisDef_298 i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, h_step_hyp_3440] at hc
  exact hc

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2538

end
