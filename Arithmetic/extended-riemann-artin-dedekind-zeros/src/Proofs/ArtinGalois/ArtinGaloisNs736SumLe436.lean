module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs2576ArtinGaloisEq
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs736
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_le_lem_436 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem card_le_lem_912 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → ConvexMeasureNs884 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i))
      (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (a i) (q' i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 X' →
      (∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ E.tensor_liouville_le_lem_2 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q' X')) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, hc₀⟩ := card_le_lem_1134 (L := L) κ (k + 2)
  refine ⟨κ + k + 2, c₀, ?_⟩
  intro E hE ν _ _ m r a q q' _ _ X X' hν h_eq_hyp_5914 h_step_hyp_10744 h_mem_hyp_2456 h_step_hyp_57970 h_step_hyp_47326 matrix_eq_zero_lem_168 hJ' hpr
  have h_lt_hyp_530 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have h1 := hc₀ E hE m a q X hν h_eq_hyp_5914 matrix_eq_zero_lem_168
  have h2 := hc₀ E hE m a q' X' hν h_step_hyp_10744 hJ'
  have hU : ∀ i, MatrixLinearNs1134 (X i) := ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).mp matrix_eq_zero_lem_168).1
  have hU' : ∀ i, MatrixLinearNs1134 (X' i) := ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X')).mp hJ').1
  have hmid : dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q i) (X i))
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q' i) (X' i)) ≤
        (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by
    refine (sum_le_lem_436 _ _ _).trans ?_
    calc ∑ i, dist (E.core_arithmetic_le_lem_14 (a i) (q i) (X i)) (E.core_arithmetic_le_lem_14 (a i) (q' i) (X' i))
        ≤ ∑ _i : ν, (E.Z ^ (κ + k + 2))⁻¹ :=
          Finset.sum_le_sum fun i _ =>
            h_mem_hyp_2456 i (q i) (q' i) (X i) (X' i) (h_step_hyp_57970 i) (h_step_hyp_47326 i) (hU i) (hU' i) (hpr i)
      _ = (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ := by simp
  set t : ℝ := (E.Z ^ k)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have core_arithmetic_eq_lem_1694 : (E.Z ^ (k + 2))⁻¹ = t * (E.Z ^ 2)⁻¹ := by rw [ht, pow_add, mul_inv]
  have h_le_hyp_916 : (E.Z ^ (κ + k + 2))⁻¹ = (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ := by
    rw [show κ + k + 2 = κ + (k + 2) by ring, pow_add, mul_inv]
  have hcard : (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (pow_pos h_lt_hyp_530 κ)).mpr hν
  have h_step_hyp_39600 : (Fintype.card ν : ℝ) * (E.Z ^ (κ + k + 2))⁻¹ ≤ (E.Z ^ (k + 2))⁻¹ := by
    rw [h_le_hyp_916, ← mul_assoc]
    calc (Fintype.card ν : ℝ) * (E.Z ^ κ)⁻¹ * (E.Z ^ (k + 2))⁻¹ ≤ 1 * (E.Z ^ (k + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (E.Z ^ (k + 2))⁻¹ := one_mul _
  have hZ2 : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [E.prop_fld_1142]
  have key : 3 * (E.Z ^ (k + 2))⁻¹ ≤ t := by
    rw [core_arithmetic_eq_lem_1694]
    calc 3 * (t * (E.Z ^ 2)⁻¹) = t * (3 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hZ2 matrix_linear_exists_lem_1318
      _ = t := mul_one t
  rw [dist_comm] at h2
  calc dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q' X'))
      ≤ dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q i) (X i)) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q i) (X i))
            (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q' i) (X' i)) +
          dist (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q' i) (X' i)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q' X')) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        gcongr
        exact hmid.trans h_step_hyp_39600
    _ = 3 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ t := key

end ArtinDedekindLSeries.ArtinGaloisNs736

end
