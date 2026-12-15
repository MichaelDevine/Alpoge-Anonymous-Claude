module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem sum_le_lem_1180 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem log_eq_lem_98 {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (h_eq_hyp_6340 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : ConvexMeasureNs10) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : ConvexMeasureNs1988 w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_12680 : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have prop_fld_1244 : 0 ≤ δ := le_trans (by positivity) hδ
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have h_step_hyp_38152 : ∀ i : Fin N, MatrixLinearNs1134 fun o => X o i := fun i =>
    ((convex_measure_iff_lem_316 (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (h_step_hyp_38152 i)
  choose u hu hdu using h'
  have h_step_hyp_14068 : 0 ≤ R := (hu ⟨0, by omega⟩).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have h_mem_hyp_3828 : D ≤ S := by
    have core_arithmetic_eq_lem_23628 : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have h_le_hyp_6056 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_le_hyp_12680 h_eq_hyp_6340) hδ
  have h_eq_hyp_8132 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, -⟩ := log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS h_le_hyp_6056 hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_mem_hyp_3828) h_eq_hyp_8132
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at core_arithmetic_eq_lem_15176 h_step_hyp_42908
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have h_le_hyp_11796 : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have h_eq_hyp_7622 : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 h_le_hyp_11796 (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, core_arithmetic_eq_lem_15176.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (mul_nonneg (by positivity : (0 : ℝ) ≤ N) diff_on_diff_exists_lem_8)
    nlinarith
  · have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (sum_le_lem_1180 _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have h_eq_hyp_6180 := dist_triangle v (core_arithmetic_prop_lem_1546 Finset.univ u) (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (core_arithmetic_prop_lem_1546 Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs436
