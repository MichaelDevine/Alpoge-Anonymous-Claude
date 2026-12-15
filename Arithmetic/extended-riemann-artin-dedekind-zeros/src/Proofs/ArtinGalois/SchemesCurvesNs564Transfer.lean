module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLtPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

theorem transfer : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (c : ι → ConvexMeasureNs884 L) (s : ConvexMeasureNs884 L) (G : Matrix ι ι ℤ)
      (q q' h_step_hyp_62858 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (h_step_hyp_62858 i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (W : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)) (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (h_step_hyp_62858 i))
      (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.ArtinGaloisNs1154 m s (q i)) → (∀ i, E.ArtinGaloisNs1154 m s (h_step_hyp_62858 i)) → (∀ i, E.ArtinGaloisNs1154 m (c i) (q' i)) →
      (∀ i, E.ArtinGaloisNs1154 m (c i) E.top) → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ s → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → (∀ i, E.SchemesCurvesNs40 m r (h_step_hyp_62858 i)) → (∀ i, E.P ^ r ∣ h_step_hyp_62858 i) →
      E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 W → MatrixLinearNs1134 (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
      (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (W i) ω ≠ E.matrixDef_884 G r X i ω) ≤ E.sc.τ / 16) →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 D)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r D H))) ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_hyp_16080⟩ := card_le_lem_912 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_step_hyp_5940⟩ := ArtinGaloisNs2762.convex_measure_nonempty_lem_12 (L := L) κ
  obtain ⟨c₃, hN⟩ := ArtinGaloisNs2762.card_le_lem_752 (L := L) κ
  obtain ⟨c₄, h_eq_hyp_7568⟩ := ArtinGaloisNs2762.matrix_det_le_lem_2 (L := L)
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι _ _ m r c s G q q' h_step_hyp_62858 _ _ _ X W D H hcard hr h_step_hyp_22854 diff_det_eq_of_matrix_lem_6 hFs h_step_hyp_20196 hFc h_step_hyp_36978 hRs h_le_hyp_12520 h_ideal_hyp_96 h_step_hyp_57936 h_step_hyp_12550
    log_height_le_lem_26 hX hW h_le_hyp_12488 hres
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h3 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact_mod_cast (le_trans hr h3).trans (Nat.le_ceil _)
  obtain ⟨PolynomialRingsNs280, AbelianHeightsNs252, h_step_hyp_34166, h_step_hyp_48690⟩ := h_step_hyp_5940 E h_step_hyp_29610 r q h_step_hyp_62858 X D H hcard hr (fun i => (h_ideal_hyp_96 i).2.1) log_height_le_lem_26 hX h_le_hyp_12488
  rw [h_eq_hyp_7568 E h_ne_zero_hyp_986 m r G s c h_step_hyp_62858 D PolynomialRingsNs280 H AbelianHeightsNs252 h_step_hyp_20196 h_step_hyp_36978 diff_det_eq_of_matrix_lem_6 h_eq_hyp_5682 log_height_le_lem_26 h_le_hyp_12488 h_step_hyp_34166]
  have h_step_hyp_59910 : E.IsArtinGaloisPropPred54 PolynomialRingsNs280 := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.computable_eq_lem_10 h_step_hyp_34166
  have h_le_hyp_7098 : E.IsArtinGaloisPropPred54 (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252) := ArtinGaloisNs2762.artin_galois_prop_of_matrix_det_lem_6 E G r PolynomialRingsNs280 AbelianHeightsNs252 h_eq_hyp_5682 log_height_le_lem_26 diff_det_eq_of_matrix_lem_6 h_step_hyp_34166
  have h_le_hyp_2576 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have h1 : dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 PolynomialRingsNs280)) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_step_hyp_16080 E h_step_hyp_23638 m r (fun _ => s) q h_step_hyp_62858 X PolynomialRingsNs280 hcard hFs h_step_hyp_20196 (fun _ => hRs) h_ideal_hyp_96 h_step_hyp_12550 hX h_step_hyp_59910 ?_
    intro i
    have hp := h_step_hyp_48690 i
    have hτ : 0 ≤ E.sc.τ := by
      by_contra h_eventually_hyp_108
      have hneg := lt_of_not_ge h_eventually_hyp_108
      have : E.sc.τ / (32 * E.Z ^ κ) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith [PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_le_lem_3616 (fun ω => E.tensor_liouville_le_lem_2 r (PolynomialRingsNs280 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω)]
    calc card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ E.tensor_liouville_le_lem_2 r (PolynomialRingsNs280 i) o)
        = card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 r (PolynomialRingsNs280 i) ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 (fun ω => ne_comm)
      _ ≤ E.sc.τ / (32 * E.Z ^ κ) := hp
      _ ≤ E.sc.τ / 8 := div_le_div_of_nonneg_left hτ (by norm_num) (by nlinarith)
  have h2 : dist (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252))) ≤
      (E.Z ^ (k + κ + 2))⁻¹ := by
    refine h_step_hyp_16080 E h_step_hyp_23638 m r c q' (fun _ => E.top) W (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252) hcard hFc h_step_hyp_36978 h_le_hyp_12520 h_step_hyp_57936
      (fun i => ArtinGaloisNs2762.convex_measure_prop_lem_1070 E (h_step_hyp_12550 i)) hW h_le_hyp_7098 ?_
    intro i
    rw [ArtinGaloisNs2762.artin_galois_eq_of_matrix_lem_28 E G r PolynomialRingsNs280 AbelianHeightsNs252 h_eq_hyp_5682 log_height_le_lem_26 i]
    exact ArtinGaloisNs2762.artin_galois_prop_of_matrix_card_lem_4 E κ G r X W PolynomialRingsNs280 hcard hres h_step_hyp_48690 i
  have hn1 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) ≤ E.Z ^ (κ + 1) := hN E h_eq_hyp_5152 m (fun _ => s) q X hcard hFs hX
  have hn2 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252))) ≤ E.Z ^ (κ + 1) :=
    hN E h_eq_hyp_5152 m c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252) hcard h_step_hyp_36978 h_le_hyp_7098
  have h_cont_hyp_126 := ArtinGaloisNs2762.artin_galois_le_lem_832 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 PolynomialRingsNs280))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252)))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))
  rw [dist_comm] at h1
  rw [dist_comm] at h2
  have core_arithmetic_eq_lem_3242 := dist_nonneg (x := E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) h_step_hyp_62858 PolynomialRingsNs280)) (y := E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X))
  have has_deriv_eq_lem_62 := dist_nonneg (x := E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252)))
    (y := E.S.zmodZmodDef (E.artinGaloisDef_332 c q' W))
  have h_step_hyp_8436 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun _ => s) q X)) := dist_nonneg
  have h_le_hyp_5536 : 0 ≤ norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 c (fun _ => E.top) (matrixDef_102 E G r PolynomialRingsNs280 AbelianHeightsNs252))) := dist_nonneg
  have h_eq_hyp_322 : (E.Z ^ (k + κ + 2))⁻¹ * E.Z ^ (κ + 1) * 2 ≤ (E.Z ^ k)⁻¹ := by
    have deriv_coeff_nat_deg_le_lem_6 : E.Z ^ (k + κ + 2) = E.Z ^ k * E.Z ^ (κ + 1) * E.Z := by ring
    rw [deriv_coeff_nat_deg_le_lem_6]
    have core_arithmetic_exists_lem_758 : 0 < E.Z ^ k := pow_pos h_diff_hyp _
    have h_le_hyp_5262 : 0 < E.Z ^ (κ + 1) := pow_pos h_diff_hyp _
    field_simp
    nlinarith
  have e1 := mul_le_mul h1 hn2 h_le_hyp_5536 (by positivity)
  have e2 := mul_le_mul hn1 h2 has_deriv_eq_lem_62 (by positivity)
  nlinarith [h_cont_hyp_126, e1, e2, h_eq_hyp_322]

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
