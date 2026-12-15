module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_732 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      E.S.convex_measure_eq_lem_7024 (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 a q X)) = 0 ∧ dist (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 a q X)) Chain2.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := artin_galois_le_lem_2974 (L := L)
  refine ⟨c, fun E hE m q _ a X h_eq_hyp_5914 hX => ⟨(E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.A • E.ℛ.matrix_linear_exists_lem_470 a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X h_eq_hyp_5914 hX
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have h0 := convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 a q X)
  have hn : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ≤ E.Z := by nlinarith
  have hc' : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) := by
    have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact E.w.W.mass) (E.ℛ.matrix_linear_exists_lem_470 a q X)
    have h3 := convex_measure_eq_zero_lem_728 (E.ℛ.matrix_linear_exists_lem_470 a q X).matrix_linear_eq_lem_3254
    nlinarith [sq_nonneg (E.ℛ.matrix_linear_exists_lem_470 a q X).integrable_integral_eq_of_tendsto_lem]
  calc dist (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 a q X)) Chain2.o = norm_integral_eq_of_measurable_lem (E.A • E.ℛ.matrix_linear_exists_lem_470 a q X).matrix_linear_eq_lem_3254 :=
        E.S.norm_iff_lem.abs_eq_zero_lem_38 _
    _ = E.A * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X).matrix_linear_eq_lem_3254 := by rw [FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem sum_ne_zero_lem_48 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : ArtinGaloisNs950 L) (X : towerBound → convexMeasureDef_696 E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.IsLogExpLePred8 x = E.IsLogExpLePred8 y → x = y) →
      (∀ V, E.sumDef_312 g V ≤ r₀) → E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred g) q → E.SchemesCurvesNs40 m r₀ q → MatrixLinearNs1134 X → E.S.convex_measure_eq_lem_7024 n = 0 →
      dist n Chain2.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := artin_galois_eq_zero_lem_842 hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq h_eq_hyp_7156 h_eq_hyp_5914 h_step_hyp_57970 hX hvol hdist => ?_⟩
  classical
  have h_step_hyp_59282 : ∀ f : ArtinGaloisNs950 L, E.convex_measure_ne_zero_lem_166 (fun τ j k => if k < f τ j then 1 else 0) = E.IsSubmoduleIffPred f := by
    intro f
    funext τ k μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have witt_subspace_eq_zero_lem_174 : ∀ f : ArtinGaloisNs950 L, (∀ τ, ∀ j < E.CoreArithmeticNs2718, f τ j = 0) → E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred f) q X) n = 0 := by
    intro f hf
    have e : E.IsSubmoduleIffPred f = 0 := by
      funext τ k μ
      simp only [SchemesCurvesNs564.IsSubmoduleIffPred, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.norm_iff_lem.mvpoly_poly_eq_lem_1076 n
  set v : ConvexMeasureNs1294 L := fun τ j k => if k < g τ j then 1 else 0 with core_arithmetic_eq_lem_15176
  have h_step_hyp_45388 : E.convex_measure_ne_zero_lem_166 v = E.IsSubmoduleIffPred g := h_step_hyp_59282 g
  have hu := hc E hE m r₀ q v g X n hm h_eq_hyp_5914.2.2.1 h_eq_hyp_5914.2.1 hr hg (by rw [h_step_hyp_45388]; exact h_eq_hyp_5914.2.2.2.1)
    (fun τ j μ => by rw [h_step_hyp_45388]) h_eq_hyp_7156 h_eq_hyp_5914.2.2.2.2 h_step_hyp_57970 hX hvol hdist
  rw [h_step_hyp_45388] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.IsLogExpLePred8) (t := E.IsSumProdNeZeroPred)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set h_step_hyp_49058 : ArtinGaloisNs950 L := fun τ j => if E.IsLogExpLePred8 (τ, j) = V then g τ j else 0 with hgV
  have hres : E.matrixDef_392 v V = fun τ j k => if k < h_step_hyp_49058 τ j then 1 else 0 := by
    funext τ j k
    simp only [SchemesCurvesNs564.matrixDef_392, core_arithmetic_eq_lem_15176, hgV]
    by_cases hV : E.IsLogExpLePred8 (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, h_step_hyp_59282]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, h_ne_zero_hyp_1138⟩ := hex
    have h_mem_hyp_1546 : E.IsLogExpLePred8 x₀ = V := (Finset.mem_filter.1 hx₀).2
    have matrix_linear_le_lem_796 : h_step_hyp_49058 = artinGaloisDef_1080 x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, artinGaloisDef_1080]
      by_cases h_le_hyp_14316 : (τ, j) = x₀
      · subst h_le_hyp_14316
        simp [h_mem_hyp_1546]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => h_le_hyp_14316 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra coeff_ne_zero_of_val_lem
          exact h_le_hyp_14316 (huniq (τ, j) x₀ coeff_ne_zero_of_val_lem h_ne_zero_hyp_1138 (hV.trans h_mem_hyp_1546.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, matrix_linear_le_lem_796]
    · intro x hx coeff_ne_zero_of_val_lem
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact coeff_ne_zero_of_val_lem (huniq x x₀ h h_ne_zero_hyp_1138 ((Finset.mem_filter.1 hx).2.trans h_mem_hyp_1546.symm))
      rw [hgx]
      exact witt_subspace_eq_zero_lem_174 _ fun τ j _ => by simp [artinGaloisDef_1080]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [witt_subspace_eq_zero_lem_174 h_step_hyp_49058 ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (witt_subspace_eq_zero_lem_174 _ fun τ j _ => by simp [artinGaloisDef_1080]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end ArtinDedekindLSeries.SchemesCurvesNs564

end
