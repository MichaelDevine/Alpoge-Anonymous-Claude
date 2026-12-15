module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLawsConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs842ConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
include hm core_arithmetic_eq_lem_15176
theorem card_le_lem_308 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => z ⊞₂ y i) β ≤ diff_matrix_det_eq_lem v y β + Fintype.card ρ * z.integrable_integral_eq_of_tendsto_lem := by
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, ← ConvexMeasureNs842.card_le_lem_614, add_comm, ← FilteredRingGrading.convex_measure_eq_lem_1062]
  exact FilteredRingGrading.integrable_le_lem_14 (ConvexMeasureNs842.convex_measure_le_lem_1642 core_arithmetic_eq_lem_15176 z y β)
theorem convex_measure_le_lem_3168 {M' : ConvexMeasureNs826.{u} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => d.convexMeasureDef_370 (y i)) β ≤ diff_matrix_det_eq_lem v y β :=
  integral_mono (integrable_eq_lem_80 (d.mass_2.trans hm) core_arithmetic_eq_lem_15176 _ β) (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β)
    fun _ => sub_le_sub_right (ConvexMeasureNs842.convex_measure_le_lem_2622 d _) _
theorem convex_measure_eq_lem_6142 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ h_step_hyp_29182 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [convex_measure_eq_lem_5090, ← FilteredRingGrading.convex_measure_eq_lem_5132, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (y i)]
  simp only [split]
  simpa [FilteredRingGrading.integral_le_lem_12, hz] using card_le_lem_308 hm core_arithmetic_eq_lem_15176 (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem convex_measure_le_lem_1194 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (C : M.ConvexMeasureClassesNs)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i)) β ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β := by
  have abs_le_lem_984 : ∀ x, tensorLiouvilleDef_126 (C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 z) (C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x) = tensorLiouvilleDef_126 z x := fun x => C.convex_measure_eq_lem_4656 hC (by
    rw [tensorLiouvilleDef_126, convex_measure_le_lem_3588, convex_measure_le_lem_3988, convex_measure_eq_zero_lem_266]
    ring)
  have box : ∀ i, C.convex_measure_eq_lem_2172 (ϱ • z ⊞₂ y i) = C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (ϱ • z) ⊞₂ C.convex_measure_eq_lem_2172 (y i) := fun i =>
    C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_24402 (by rw [C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_14476, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, abs_le_lem_984])
  simp only [box]
  simpa [C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_242, FilteredRingGrading.integral_le_lem_12, hz] using
    card_le_lem_308 (C.core_arithmetic_le_of_poly_lem_2.mass_2.trans hm) core_arithmetic_eq_lem_15176 (C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (ϱ • z)) (fun i => C.convex_measure_eq_lem_2172 (y i)) β
private theorem convex_measure_le_lem_216 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, z.schemes_curves_eq_lem_2 {a} = 0) (C : M.ConvexMeasureClassesNs)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).ConvexMeasureNs78 ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) 0 ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(ConvexMeasureNs842.tendsto_card_sum_eq_lem (κ := κ) (g := g) (ξ := ξ) C sum_le_lem_288).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small h_lt_hyp_82
  linarith [ConvexMeasureNs842.card_sum_le_lem_132 C hg hy h_lt_hyp_82 hm core_arithmetic_eq_lem_15176 ξ.2, convex_measure_le_lem_1194 hm core_arithmetic_eq_lem_15176 hz C hC y 0 ϱ]
theorem convex_measure_le_lem_3364 {z : M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) (sum_le_lem_288 : ∀ a, z.schemes_curves_eq_lem_2 {a} = 0) (C : M.ConvexMeasureClassesNs)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β ≤ diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).convex_measure_eq_lem_126 (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).convex_measure_le_lem_8 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.matrixLinearDef_1292.mass_2 = 1 := C.core_arithmetic_le_of_poly_lem_2.mass_2.trans hm
  have h_step_hyp_13356 : diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 ((x i).convex_measure_le_lem_8 n)) 0 - diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).convex_measure_le_lem_8 n) := by
    refine (le_abs_self _).trans ((abs_sum_le_lem_64 hm' core_arithmetic_eq_lem_15176 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [ConvexMeasureNs826.ConvexMeasureClassesNs.tensor_liouville_eq_lem_750, dist_comm] using C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul (x i) ((x i).convex_measure_le_lem_8 n)
  filter_upwards [convex_measure_le_lem_216 hm core_arithmetic_eq_lem_15176 hz sum_le_lem_288 C hC (fun i => FilteredRingGrading.convex_measure_prop_lem_1338 (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have sum_ne_zero_of_abs_lem : diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ x i) 0 - diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ (x i).convex_measure_le_lem_8 n) 0 ≤
      ∑ i, dist (x i) ((x i).convex_measure_le_lem_8 n) := by
    refine (le_abs_self _).trans ((abs_sum_le_lem_64 hm core_arithmetic_eq_lem_15176 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using convex_measure_eq_lem_7224 (ϱ • z) (x i) (ϱ • z) ((x i).convex_measure_le_lem_8 n)
  have raise : diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ y i) β = diff_matrix_det_eq_lem v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [sum_le_lem_1168 hm core_arithmetic_eq_lem_15176 _ β, x, convex_measure_eq_lem_5090 (ϱ • z), FilteredRingGrading.convex_measure_eq_lem_6664]
  have h_step_hyp_55426 : diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (y i)) β = diff_matrix_det_eq_lem v (fun i => C.convex_measure_eq_lem_2172 (x i)) 0 := sum_le_lem_1168 hm' core_arithmetic_eq_lem_15176 _ β
  linarith
end

end PlacedTensorLiouville
