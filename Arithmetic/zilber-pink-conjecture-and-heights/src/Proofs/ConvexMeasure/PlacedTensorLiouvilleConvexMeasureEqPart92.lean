module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs842ConvexMeasureLePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem convex_measure_eq_lem_5108 (C : M.ConvexMeasureClassesNs) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    ConvexMeasureNs826.matrixLinearDef_900 (C.convexMeasureDef_832 Unit S ⊓ C.convexMeasureDef_832 Unit T) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ T) := by
  refine Eq.trans ?_ (C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 Unit (S ⊓ T))
  show _ = ConvexMeasureNs826.matrixLinearDef_900 (C.convexMeasureDef_832 Unit (S ⊓ T))
  rw [← inf_idem (C.convexMeasureDef_832 Unit (S ⊓ T)), C.matrix_linear_eq_lem_11376, C.matrix_linear_eq_lem_11376]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, ConvexMeasureNs826.convex_measure_eq_lem_7474 _ (by rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262])]
  have z : ∀ U ≤ T, ConvexMeasureNs826.convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((ConvexMeasureNs826.convex_measure_iff_lem_56 _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262]; exact hU.trans l)))).trans (ConvexMeasureNs826.convex_measure_eq_lem_3434 _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem convex_measure_eq_lem_3686 (C : M.ConvexMeasureClassesNs) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = tensorLiouvilleDef_126 x y := by
  rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.convex_measure_eq_lem_4326 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) (μ := x.complex_analytic_eq_lem_698 y) fun a b => by
    rw [FilteredRingGrading.tendsto_eq_lem_66]; exact (convex_measure_eq_lem_5108 C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
include hm core_arithmetic_eq_lem_15176
theorem card_le_lem_308 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => z ⊞₂ y i) β ≤ diff_matrix_det_eq_lem v y β + Fintype.card ρ * z.integrable_integral_eq_of_tendsto_lem := by
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, ← ConvexMeasureNs842.card_le_lem_614, add_comm, ← FilteredRingGrading.convex_measure_eq_lem_1062]
  exact FilteredRingGrading.convex_measure_le_lem_610 (ConvexMeasureNs842.convex_measure_le_lem_1642 core_arithmetic_eq_lem_15176 z y β)
theorem convex_measure_le_lem_3168 {M' : ConvexMeasureNs826.{u} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => d.convexMeasureDef_370 (y i)) β ≤ diff_matrix_det_eq_lem v y β := by
  refine integral_mono (integrable_eq_lem_80 (d.mass_2.trans hm) core_arithmetic_eq_lem_15176 _ β) (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β) fun b => ?_
  simp only [IsMatrixCardMatrixLtPred, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]
  exact sub_le_sub_right (ConvexMeasureNs842.convex_measure_le_lem_2622 d _) _
private theorem convex_measure_le_lem_3510 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β ≤ diff_matrix_det_eq_lem v y β := by
  simpa only [FilteredRingGrading.integral_le_lem_12, hz, mul_zero, add_zero] using card_le_lem_308 hm core_arithmetic_eq_lem_15176 (ϱ • z) y β
theorem convex_measure_eq_lem_6142 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ h_step_hyp_29182 h => by
  have e : ∀ i, h_step_hyp_29182 • z ⊞₂ y i = (h_step_hyp_29182 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [convex_measure_eq_lem_5090 _ (ϱ • z ⊞₂ y i), convex_measure_eq_lem_5090 (ϱ • z), FilteredRingGrading.convex_measure_eq_lem_5132, add_tsub_cancel_of_le h, convex_measure_eq_lem_5090]
  simpa only [← e] using convex_measure_le_lem_3510 hm core_arithmetic_eq_lem_15176 hz (fun i => ϱ • z ⊞₂ y i) β (h_step_hyp_29182 - ϱ)
theorem convex_measure_le_lem_3364 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, z.schemes_curves_eq_lem_2 {a} = 0) (C : M.ConvexMeasureClassesNs)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β + ε := by
  have hm' : C.matrixLinearDef_1292.mass_2 = 1 := C.core_arithmetic_le_of_poly_lem_2.mass_2.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ w i) 0 ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).convex_measure_eq_lem_126 (β i)) ε hε] with ϱ h_lt_hyp_82
    rw [sum_le_lem_1168 hm core_arithmetic_eq_lem_15176, sum_le_lem_1168 hm' core_arithmetic_eq_lem_15176]
    simp only [convex_measure_eq_lem_5090 (ϱ • z), ← FilteredRingGrading.convex_measure_eq_lem_6664] at h_lt_hyp_82 ⊢
    exact h_lt_hyp_82
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).convex_measure_le_lem_8 A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (FilteredRingGrading.tendsto_abs_integral_eq_lem (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (ConvexMeasureNs842.tendsto_card_sum_eq_lem C (g := g) (ξ := A) (κ := κ) sum_le_lem_288)).2 (ε / 3) (by positivity)]
    with ϱ h_lt_hyp_82 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_lt_hyp_82]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ u) = ϱ • C.convex_measure_eq_lem_2172 z ⊞₂ C.convex_measure_eq_lem_2172 u := fun u => by
    rw [← C.tensor_liouville_eq_lem_750, C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_24402 (by rw [convex_measure_eq_lem_500, C.tensor_liouville_eq_lem_750, C.tensor_liouville_eq_lem_750, convex_measure_eq_lem_3686 C u _ cmp, convex_measure_eq_lem_500]),
      C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_14476]; rfl
  have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3510 hm' core_arithmetic_eq_lem_15176 (z := C.convex_measure_eq_lem_2172 z) ((C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_242 z).trans hz)
    (fun i => C.convex_measure_eq_lem_2172 ((w i).convex_measure_le_lem_8 A)) 0 ϱ
  simp only [← e] at matrix_linear_eq_lem_9940
  have e1 := (abs_sum_le_lem_64 hm core_arithmetic_eq_lem_15176 (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).convex_measure_le_lem_8 A) 0).trans
    (Finset.sum_le_sum fun i _ => (convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (abs_sum_le_lem_64 hm' core_arithmetic_eq_lem_15176 (fun i => C.convex_measure_eq_lem_2172 ((w i).convex_measure_le_lem_8 A)) (fun i => C.convex_measure_eq_lem_2172 (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, matrix_linear_eq_lem_9940,
    ConvexMeasureNs842.card_sum_le_lem_132 C hg (fun i => FilteredRingGrading.convex_measure_prop_lem_1338 (w i) A) h_lt_hyp_82 hm core_arithmetic_eq_lem_15176 A.coe_nonneg]
end

end PlacedTensorLiouville
