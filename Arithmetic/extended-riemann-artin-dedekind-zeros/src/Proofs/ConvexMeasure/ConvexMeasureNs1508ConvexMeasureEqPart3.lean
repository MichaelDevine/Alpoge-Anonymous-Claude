module
public import Proofs.ConvexMeasure.FilterConvexMeasure206
public import Proofs.ConvexMeasure.FilterConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

private theorem convex_measure_eq_of_zmod_lem_202 (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (n : ℕ) {a a' : ℕ → ℝ → ℝ≥0}
    (h : ∀ j, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a j μ = a' j μ) (E : towerBound → ZMod (p ^ n)) :
    AnalyticZeroFree.primeZmodDef_20 S n a E = AnalyticZeroFree.primeZmodDef_20 S n a' E := by
  unfold AnalyticZeroFree.primeZmodDef_20
  refine convex_measure_eq_lem_5068 fun j _ => ?_
  congr 1
  funext μ
  by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, h j μ hμ, h (j + 1) μ hμ]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

private theorem convex_measure_eq_of_zmod_lem_232 (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (n : ℕ) {σ : Type} [Fintype σ] {a a' : σ → ℕ → ℝ → ℝ≥0}
    (h : ∀ α j, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a α j μ = a' α j μ) (E : towerBound → σ → ZMod (p ^ n)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a E = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a' E := by
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  exact convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_of_zmod_lem_202 S n (h α) _

private theorem convex_measure_eq_of_zmod_lem_444 (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (n : ℕ) {r : ℕ} {a a' : AbsAbsStruct r}
    (h : ∀ i j, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a i j μ = a' i j μ) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v : Node2) :
    IsAbsZmodPropPred8 S n a Z v = IsAbsZmodPropPred8 S n a' Z v := by
  cases v with
  | none => exact convex_measure_eq_of_zmod_lem_232 S n (fun i => h (Fin.rev i)) Z
  | some t => exact convex_measure_eq_of_zmod_lem_232 S n h _

private theorem measurable_prime_zmod_le_lem (ϖ : ℝ≥0) (v : Fin 3) : ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem v) = 5 * ϖ * (polynomial_rings_exists_lem_10 v).toNNReal := by
  apply NNReal.eq
  fin_cases v <;> simp [mvpolyPolyDef_574, polynomial_rings_dvd_of_mvpoly_poly_lem, polynomial_rings_exists_lem_10, A] <;> norm_num <;> ring

theorem convex_measure_eq_of_measurable_prime_lem_2 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {κ m : ℕ}
    (h_eq_hyp_7688 : m < (P : ℕ)) {ϖ : ℝ≥0} (hϖ : 1 ≤ ϖ) {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥)
    (h_subset_hyp_84 : 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ))) (E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n))
    (hE : MatrixLinearNs1134 fun o α => E α o) :
    dist ((w.core P).convexMeasureDef_4 (ϖ⁻¹ • zmodDef_6 (P : ℕ) (zmodDef_308 P) (fun x => (ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) •
        core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
          IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) •
            AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
            (fun o i => E (k, i) o) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) (Node2.IsSubmoduleIffPred P (some 0))))
      ((w.core P).convexMeasureDef_4 (((5 * m : ℕ) : ℝ≥0) • core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n
          (fun _ : Fin (m + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0)))
          (fun o i => E (k, i) o))) ≤
      Real.sqrt (κ * ((m + 1) * m ^ 2 * sc.n * Real.log P)) / ϖ := by
  have h_step_hyp_47430 : PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.matrix_linear_mem_lem_64.1 P
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := (lt_of_lt_of_le one_pos hϖ).ne'
  set γ : ℝ → ℝ≥0 := 𝒥.indicator fun _ => (1 : ℝ≥0) with h_step_hyp_14522
  set J' : Set ℝ := 𝒥 ∩ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) with hJ'
  set γ' : ℝ → ℝ≥0 := J'.indicator fun _ => (1 : ℝ≥0) with h_step_hyp_16138
  have hγ : ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), γ μ = γ' μ := by
    intro μ hμ
    by_cases h : μ ∈ 𝒥
    · rw [h_step_hyp_14522, h_step_hyp_16138, Set.indicator_of_mem h, Set.indicator_of_mem (show μ ∈ J' from ⟨h, hμ⟩)]
    · rw [h_step_hyp_14522, h_step_hyp_16138, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (show μ ∉ J' from fun h' => h h'.1)]
  have h_eq_hyp_4536 : ∀ j, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ),
      AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ j μ = AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ' j μ := by
    intro j μ hμ
    unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
    split_ifs
    · exact hγ μ hμ
    · rfl
  have h_measurable_hyp_122 : MeasurableSet J' := h_measurable_hyp_16.inter (h_step_hyp_47430 ▸ measurableSet_Ioo)
  have hmeas : Measurable γ' := measurable_const.indicator h_measurable_hyp_122
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∃ B : ℝ≥0, ∀ μ, γ' μ ≤ B := ⟨1, fun μ => by
    rw [h_step_hyp_16138]; unfold Set.indicator; split_ifs <;> simp⟩
  have hst : AnalyticZeroFree.ConvexMeasureNs1910 sc.n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ') := AnalyticZeroFree.Cone.convex_measure_prop_of_measurable_lem_60 hmeas supp_coeff_le_of_mvpoly_poly_lem_80 le_rfl
  have hUT : IsConvexMeasureEqPred56 sc.n (convexMeasureDef_56 m sc.n γ') := fun i => by
    unfold convexMeasureDef_56
    rw [← Nat.cast_smul_eq_nsmul ℝ≥0]
    obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := hst
    refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨((m - (i : ℕ) : ℕ) : ℝ≥0) * B, fun j μ => ?_⟩,
      fun j μ => ?_, fun j hj => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
    · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]
  set Z : towerBound → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n) := fun ω k i => E (k, i) ω with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE (Equiv.curry _ _ _)
  have h_lt_hyp_1880 : ∀ k, MatrixLinearNs1134 fun ω => Z ω k := MatrixLinearNs1134.mvpoly_poly_eq_lem (E := fun k ω => Z ω k) IsConvexMeasureExistsPred82
  have h_step_hyp_21432 : J' ⊆ Set.Ici (2 * (((5 : ℝ≥0) * ϖ : ℝ≥0) : ℝ)) ∩ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) := by
    intro μ hμ
    refine ⟨?_, hμ.2⟩
    have := h_subset_hyp_84 hμ.1
    simp only [Set.mem_Ici] at this ⊢
    push_cast
    linarith
  have key := convex_measure_eq_of_measurable_zmod_lem_2 (w.sys P h7) w.matrix_linear_mem_lem_64 sc.core_arithmetic_le_lem_838 h7 h_eq_hyp_7688 IsConvexMeasureExistsPred82 h_measurable_hyp_122 h_step_hyp_21432
  have hL : (fun x => (ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) • core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ)
        (fun o i => E (k, i) o) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x))) =
      fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        IsAbsZmodPropPred8 (w.sys P h7) sc.n (((5 : ℝ≥0) * ϖ * (polynomial_rings_exists_lem_10 (zmodDef_330 P x)).toNNReal) • convexMeasureDef_56 m sc.n γ')
          (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 P x)) := by
    funext x
    rw [measurable_prime_zmod_le_lem, convex_measure_eq_lem_336]
    refine convex_measure_eq_lem_5068 fun k _ => ?_
    rw [convex_measure_eq_lem_6202 (w.sys P h7) hUT _ (h_lt_hyp_1880 k)]
    congr 1
    refine convex_measure_eq_of_zmod_lem_444 (w.sys P h7) sc.n (fun i j μ hμ => ?_) _ _
    simp only [convexMeasureDef_56, Pi.smul_apply]
    rw [h_eq_hyp_4536 j μ hμ]
  have h_eq_hyp_7626 : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ) (fun o i => E (k, i) o)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ') fun ω => Z ω k :=
    convex_measure_eq_lem_5068 fun k _ => convex_measure_eq_of_zmod_lem_232 (w.sys P h7) sc.n (fun _ j μ hμ => h_eq_hyp_4536 j μ hμ) _
  have h_le_hyp_14146 : (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n
      (fun _ : Fin (m + 1) => ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ') fun ω => Z ω k) =
      ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) • core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) sc.n
        (fun _ : Fin (m + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n γ') fun ω => Z ω k := by
    rw [convex_measure_eq_lem_336]
    exact convex_measure_eq_lem_5068 fun k _ => AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P h7) (fun _ => hst) _ (h_lt_hyp_1880 k)
  have hc : ((5 * m : ℕ) : ℝ≥0) = ϖ⁻¹ * ((5 : ℝ≥0) * ϖ * (m : ℝ≥0)) := by
    field_simp
    push_cast
    ring
  rw [hL, h_eq_hyp_7626, hc, ← smul_smul, ← h_le_hyp_14146, (w.core P).convex_measure_eq_lem_1636.dist_eq, CoreArithmeticNs3666.convex_measure_eq_zero_lem,
    div_eq_inv_mul, NNReal.coe_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (le_abs_self _).trans (Real.abs_le_sqrt key)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1508
