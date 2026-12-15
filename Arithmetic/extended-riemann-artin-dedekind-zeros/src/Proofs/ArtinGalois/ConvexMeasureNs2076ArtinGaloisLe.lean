module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_of_prime_lem_6 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} (hω : w.ArtinGaloisNs846 ω) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {x : ∀ P : Nat.Primes, (w.A.res P).M.F} {e δ ν : ℝ} (h : CoreArithmeticNs3040 w ω y x e δ)
    (hδ : δ ≤ 1 / 2) (hx : ∀ P ∈ ω.S, norm_integral_eq_of_measurable_lem (x P) ≤ ν) : norm_integral_eq_of_measurable_lem y ≤ ν + 3 * e + δ := by
  classical
  obtain ⟨g, hg0, IsSumExistsPred28, h_step_hyp_56812⟩ := h
  have hw0 := ω.nonneg
  have he0 : 0 ≤ e :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (hw0 P) (hg0 P)) IsSumExistsPred28
  set G := ω.S.filter (fun P => dist (w.zmodZmodDef P y) (x P) ≤ g P + δ ∧ 0 < ω.w P) with hG
  have h_eq_hyp_5290 : 1 / 2 ≤ ∑ P ∈ G, ω.w P := by
    unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h_step_hyp_56812
    have hsplit := Finset.sum_filter_add_sum_filter_not ω.S
      (fun P => dist (w.zmodZmodDef P y) (x P) ≤ g P + δ) ω.w
    have hG' : ∑ P ∈ ω.S.filter (fun P => dist (w.zmodZmodDef P y) (x P) ≤ g P + δ), ω.w P =
        ∑ P ∈ G, ω.w P := by
      rw [hG, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases h1 : dist (w.zmodZmodDef P y) (x P) ≤ g P + δ
      · by_cases h2 : 0 < ω.w P
        · simp [h1, h2]
        · have h3 : ω.w P = 0 := le_antisymm (not_lt.1 h2) (hw0 P)
          simp [h1, h3]
      · simp [h1]
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    have h4 : ∑ P ∈ ω.S.filter (fun P => ¬ dist (w.zmodZmodDef P y) (x P) ≤ g P + δ), ω.w P ≤ δ := by
      convert h_step_hyp_56812 using 2
    linarith
  have h_nonempty_hyp_28 : G.Nonempty := Finset.nonempty_of_sum_ne_zero (f := ω.w) (ne_of_gt (by linarith))
  obtain ⟨P, hPG, h_abs_le_hyp_186⟩ := Finset.exists_le_of_sum_le (f := fun P => ω.w P * g P)
    (g := fun P => ω.w P * (2 * e)) h_nonempty_hyp_28 (by
      have hsub : ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun P _ _ => mul_nonneg (hw0 P) (hg0 P)
      have hmul : ∑ P ∈ G, ω.w P * (2 * e) = (∑ P ∈ G, ω.w P) * (2 * e) := Finset.sum_mul _ _ _ |>.symm
      show ∑ P ∈ G, ω.w P * g P ≤ ∑ P ∈ G, ω.w P * (2 * e)
      rw [hmul]
      nlinarith)
  obtain ⟨h_step_hyp_36616, hdist, h_lt_hyp_888⟩ : P ∈ ω.S ∧ dist (w.zmodZmodDef P y) (x P) ≤ g P + δ ∧ 0 < ω.w P := by
    have := Finset.mem_filter.1 hPG
    exact ⟨this.1, this.2.1, this.2.2⟩
  have h_step_hyp_13988 : g P ≤ 2 * e := le_of_mul_le_mul_left h_abs_le_hyp_186 h_lt_hyp_888
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω (Finset.mem_coe.2 h_step_hyp_36616)
  have h_mem_hyp_942 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
  have h_le_hyp_14552 : PlacedTensorLiouville.mass_2 ((w.A.res P).M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact (w.A.res P).mass
  have hyc : norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    have h1 := FilteredRingGrading.convex_measure_eq_lem_4926 h_mem_hyp_942 y
    rw [hy.mean] at h1
    exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (by rw [h1]; ring)
  have hy1 : norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y).matrix_linear_eq_lem_3254 := by
    rw [hyc, w.artin_galois_eq_of_prime_lem_52 hSp]
    unfold AnalyticZeroFree.Field.ConvexMeasureReductionNs.primeDef_126
    exact (AnalyticZeroFree.Field.TensorLiouvilleNs6.core_arithmetic_le_lem_5550 (w.res (w.convexMeasureDef_482 P hSp)) y).symm
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y) ≤ norm_integral_eq_of_measurable_lem (x P) + dist (w.zmodZmodDef P y) (x P) := by
    unfold CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
    linarith [dist_triangle (w.zmodZmodDef P y) (x P) 0]
  calc norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y).matrix_linear_eq_lem_3254 := hy1
    _ ≤ norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y) := FilteredRingGrading.matrix_linear_le_lem_668 h_le_hyp_14552 _
    _ ≤ norm_integral_eq_of_measurable_lem (x P) + dist (w.zmodZmodDef P y) (x P) := h_eq_hyp_6180
    _ ≤ ν + (g P + δ) := add_le_add (hx P h_step_hyp_36616) hdist
    _ ≤ ν + 3 * e + δ := by linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
