module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

structure ConvexMeasureNs2074 (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs n n'
  range : c.R = R
  z : c.z = convex_measure_eq_lem_3002 R ((κ • n).convex_measure_eq_lem_126 θ)
  convex_measure_eq_lem_4796 : ∀ S, FilteredRingGrading.ConvexMeasureShiftNs2 n n' S → FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' S

theorem convex_measure_exists_lem_440 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, ConvexMeasureNs2074 n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := convex_measure_eq_lem_7418 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem convex_measure_prop_of_prime_lem_44 (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    ConvexMeasureNs2074 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (convexMeasureDef_230 p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (convex_measure_eq_lem_7418 h (prime_ne_zero_lem_14 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem convex_measure_eq_lem_1796 (f : M.Sub Unit →o N.Sub Unit) (core_arithmetic_eq_lem_15176 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_lem_3002 R ((κ • n).convex_measure_eq_lem_126 θ)) = convex_measure_eq_lem_3002 R ((κ • FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht n).convex_measure_eq_lem_126 θ) := by
  rw [← FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  exact congrArg (FilteredRingGrading.convex_measure_prop_lem 1 0 one_pos) (FilteredRingGrading.convex_measure_eq_lem_3446 f core_arithmetic_eq_lem_15176 ht R ((κ • n).convex_measure_eq_lem_126 θ))

namespace ConvexMeasureNs2074
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : ConvexMeasureNs2074 n n' κ θ R c)
include h
theorem polynomial_rings_prop_lem_2038 {x} (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x := fun a => h.convex_measure_eq_lem_4796 _ (hx a)

theorem abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' c.z' :=
  h.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 c.matrix_linear_eq_lem_3368 (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640) (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652)

theorem convex_measure_prop_lem_644 {u u'} (hu : FilteredRingGrading.ConvexMeasureShiftNs u u') (h₁ : FilteredRingGrading.WittSubspacePointsNs4 u u' n) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 u u' n') :
    FilteredRingGrading.WittSubspacePointsNs4 u u' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 u u' c.z' :=
  have := h.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 hu h₁ h₂
  hu.convex_measure_prop_lem_1792 c.matrix_linear_eq_lem_3368 (h.polynomial_rings_prop_lem_2038 this.1) (h.polynomial_rings_prop_lem_2038 this.2)

theorem convex_measure_exists_lem_134 {y} (hy : FilteredRingGrading.ConvexMeasureShiftNs c.z y) (hk : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : c.z' = y := (c.matrix_linear_eq_lem_3368.convex_measure_lt_lem_90 hy (h.polynomial_rings_prop_lem_2038 hk)).symm

theorem abs_exists_lem_358 (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, FilteredRingGrading.convex_measure_eq_lem_7182 hκ _ _⟩), .inr (.inl rfl)]

theorem integral_le_lem (hM : M.mass_2 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / κ := by
  have hM' : mass_2 (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_124 (convex_measure_eq_zero_lem_706 c.matrix_linear_eq_lem_3368 _) h.matrix_linear_eq_lem_3368 ((h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 ?_) fun a => ?_
    · exact ConvexMeasureNs1122.smul ((h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 h.abs_le_lem_984.2) _
    · exact (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R) ≤ 1 := by
    simpa only [h.z, convex_measure_eq_lem_3002, hM', Real.sqrt_one, mul_one, dist_comm] using
      FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R)
  have h₂ : dist (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R) ((κ • n).convex_measure_le_lem_8 R) ≤ 1 := by
    refine ((FilteredRingGrading.abs_integral_eq_lem_10 _).dist_le_mul _ _).trans ?_
    rwa [FilteredRingGrading.sqrt_abs_le_lem_10 hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).convex_measure_le_lem_8 R) (κ • n) = κ * dist n (n.convex_measure_le_lem_8 ϱ) := by
    rw [hR, FilteredRingGrading.convex_measure_lt_lem_384 hκ, CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R) ((κ • n).convex_measure_le_lem_8 R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.convex_measure_le_lem_8 ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end ConvexMeasureNs2074

section h_step_hyp_35376
variable (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) {x : ℤ → M.F} {R : ℕ}

private theorem schemes_curves_eq_lem_1656 (hx : ∀ m, ConvexMeasureNs836 (x m) R) : ∃ y : M.F, ConvexMeasureNs836 y R ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' y ∧
    ∀ m t, y.step t ⊓ abs_exists_lem_108 e m = (x m).step t ⊓ abs_exists_lem_108 e m := by
  have int : ∀ a : ℝ, ((IsMatrixLinearLePred72 e).sup fun m => (x m).step a ⊓ abs_exists_lem_108 e m) =
      (IsMatrixLinearLePred72 e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ abs_exists_lem_108 e m := fun a => by simp only [← (hx _).1 a]
  have low : ((IsMatrixLinearLePred72 e).sup fun m => (x m).step (-R) ⊓ abs_exists_lem_108 e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact matrix_linear_eq_lem_2464 e
  have high : ((IsMatrixLinearLePred72 e).sup fun m => (x m).step (R + 1) ⊓ abs_exists_lem_108 e m) = ⊥ := by simp [(hx _).2.2]
  have convexMeasureDef_370 : ConvexMeasureRingNs fun a : ℝ => (IsMatrixLinearLePred72 e).sup fun m => (x m).step a ⊓ abs_exists_lem_108 e m := by
    refine .convex_measure_prop_lem_4 (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨convexMeasureDef_370.convexMeasureDef_370, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [ConvexMeasureRingNs.convex_measure_eq_lem_1106]
    exact sum_mem_lem_1382 _ fun m => inf_le_right
  rw [ConvexMeasureRingNs.convex_measure_eq_lem_1106, matrix_linear_mem_lem_356 _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [matrix_linear_eq_lem_9120 hm, inf_bot_eq]

theorem convex_measure_exists_lem_108 (cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z') : ∃ c, ConvexMeasureNs876 e c cs := by
  obtain ⟨y, int, matrix_linear_eventually_of_submodule_lem_4, hy⟩ := schemes_curves_eq_lem_1656 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := schemes_curves_eq_lem_1656 e fun m => (cs m).convex_measure_eq_lem_2568.mono (hR m)
  refine ⟨⟨y, y', R, FilteredRingGrading.abs_eq_lem_1090 (fun a b hab => ?_) ?_, int⟩, ⟨matrix_linear_eventually_of_submodule_lem_4, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine matrix_linear_eq_lem_5002 (e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1740 (matrix_linear_eventually_of_submodule_lem_4 a) (ky' b)).2 (FilteredRingGrading.convex_measure_eq_zero_lem_850 _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).matrix_linear_eq_lem_3368.convex_measure_eq_lem_2732 hab]
  · have mean : ∀ {u : M.F}, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' u → u.integrable_integral_eq_of_tendsto_lem = ∑ m ∈ IsMatrixLinearLePred72 e, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (abs_exists_lem_108 e m)) u := fun hu => by
      simpa [FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096] using sum_mem_lem_316 e.matrix_linear_eq_lem_3368.convex_measure_mem_lem_476 hu
    rw [mean matrix_linear_eventually_of_submodule_lem_4, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 (hk m).1 (hk m).2
    rw [matrix_linear_eq_lem_13126 (hy m), matrix_linear_eq_lem_13126 (hy' m)]
    exact matrix_linear_prop_lem_1376 (cs m).matrix_linear_eq_lem_3368 swap.1 swap.2 m
end h_step_hyp_35376

def convexMeasureDef_248 (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (k : ℤ) : ConvexMeasureNs2026.ConvexMeasureNs20 M :=
  ⟨c.z.convex_measure_eq_lem_126 k, c.z'.convex_measure_eq_lem_126 (-k), c.R + k.natAbs, c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_126 k, c.int.convex_measure_eq_lem_126 k⟩

theorem convex_measure_prop_lem_34 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {n n' : M.F} (h : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' c.z') (k : ℤ) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_248 c k).z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_248 c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end PlacedTensorLiouville.MatrixLinearNs370
