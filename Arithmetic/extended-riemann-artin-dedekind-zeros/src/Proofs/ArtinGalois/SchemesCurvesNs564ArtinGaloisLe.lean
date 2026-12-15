module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564SchemesCurves20
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.ArtinGaloisNs2538ExpSumNe
public import Proofs.ArtinGalois.ArtinGaloisNs2538ExpNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_732 (E : SchemesCurvesNs564 L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_lt_hyp_1880 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 h_lt_hyp_1880.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.val_fld_5168.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem exp_sum_ne_zero_lem_2 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : towerBound → convexMeasureDef_696 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.ArtinGaloisStruct502 f n m F Λ → f a τ i ≠ 0 →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.artinGaloisDef_610 * ∑ j ∈ Finset.range (f a τ i), E.artinGaloisDef_1208 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i)) (E.artinGaloisDef_298 i) j -
          (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q X) *
            norm_integral_eq_of_measurable_lem (E.prodDef_2 (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i (f a τ i))) q X)
          (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2538.exp_sum_ne_zero_lem hH (k + 2)
  obtain ⟨c₂, h₂⟩ := schemes_curves_prop_lem_20 hH (k + 2)
  obtain ⟨c₃, h₃⟩ := ArtinGaloisNs2538.exp_ne_zero_lem_10 hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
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
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ val_fld_588 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_mem_hyp_1680 : f a τ i ≤ F := by
    calc f a τ i ≤ sumDef_508 f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.sumDef_312 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i)) := by
          unfold sumDef_312
          have matrix_linear_eq_zero_lem_508 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.IsLogExpLePred8 x = E.IsLogExpLePred8 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDef_508 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) matrix_linear_eq_zero_lem_508
      _ ≤ F := hI.sum_le_of_log_lem _
  have hm1 : 1 ≤ m := hI.core_arithmetic_le_lem_838.trans hI.n_le_m
  have e₁ := h₁ E h_step_hyp_23638 f n m F Λ q X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX
  have e₂ := h₂ E h_step_hyp_29610 m F q (E.artinGaloisDef_1282 (sumDef_508 f) (E.IsLogExpLePred8 (τ, i))) τ i (f a τ i) X hm1 hI.prop_fld_1832
    hI.prop_fld_72 hI.combinatorics_graph_le_lem_680 (E.artin_galois_le_lem_1994 (sumDef_508 f) hV).1
    (fun j => (E.artin_galois_le_lem_390 hI hV j).trans hI.prop_fld_646)
    (fun j hj => E.artin_galois_eq_zero_lem_712 (sumDef_508 f) hV ((hI.sum_le_of_log_lem _).trans hj))
    (fun j _ => (E.artin_galois_eq_zero_lem_476 (sumDef_508 f) hf h_step_hyp_50318 hV j).1)
    (fun j => (E.artin_galois_eq_zero_lem_476 (sumDef_508 f) hf h_step_hyp_50318 hV j).2) h_lt_hyp_980 h_mem_hyp_1680 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX
  have e₃ := h₃ E h_eq_hyp_5152 f n m F Λ q X a τ i hI matrix_eq_lem_2288 h_step_hyp_14174 h_step_hyp_59220 h_le_hyp_1200 hX
  have e₄ := artin_galois_le_lem_732 E k
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
