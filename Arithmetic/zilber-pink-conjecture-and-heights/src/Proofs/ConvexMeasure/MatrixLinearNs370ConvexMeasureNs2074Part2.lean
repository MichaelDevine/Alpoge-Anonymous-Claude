module

public import Proofs.ConvexMeasure.MatrixLinearNs370MatrixLinearLePart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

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
  obtain ⟨c, hR, hz, hk⟩ := convex_measure_eq_lem_7418 h (inv_ne_zero hκ) θ R
  exact ⟨c, h, hR, by rw [hz, inv_inv], hk⟩
theorem convex_measure_prop_of_prime_lem_44 (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (j : ℕ) (θ : ℝ)
    (ϱ : ℕ) : ConvexMeasureNs2074 n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (convexMeasureDef_230 p h j θ ϱ) := by
  obtain ⟨hR, hz, hk⟩ := (convex_measure_eq_lem_7418 h (prime_ne_zero_lem_14 p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, hR, hz.trans (by rw [inv_inv]), hk⟩
theorem convex_measure_eq_lem_1796 (f : M.Sub Unit →o N.Sub Unit) (core_arithmetic_eq_lem_15176 ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ)
    (n : M.F) : FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (convex_measure_eq_lem_3002 R ((κ • n).convex_measure_eq_lem_126 θ)) =
      convex_measure_eq_lem_3002 R ((κ • FilteredRingGrading.convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht n).convex_measure_eq_lem_126 θ) := by
  rw [convex_measure_eq_lem_3002, convex_measure_eq_lem_3002, ← FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  ext a
  simp only [FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_zero_lem_412, apply_ite f, ht,
    FilteredRingGrading.convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
namespace ConvexMeasureNs2074
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : ConvexMeasureNs2074 n n' κ θ R c)
include h
theorem polynomial_rings_prop_lem_2038 {x} (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' x := fun a => h.convex_measure_eq_lem_4796 _ (hx a)
theorem abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' c.z' :=
  h.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 c.matrix_linear_eq_lem_3368 (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640) (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652)
theorem convex_measure_prop_lem_644 {u u'} (hu : FilteredRingGrading.ConvexMeasureShiftNs u u') (h₁ : FilteredRingGrading.WittSubspacePointsNs4 u u' n) (h₂ : FilteredRingGrading.WittSubspacePointsNs4 u u' n') :
    FilteredRingGrading.WittSubspacePointsNs4 u u' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 u u' c.z' :=
  (fun k => hu.convex_measure_prop_lem_1792 c.matrix_linear_eq_lem_3368 (h.polynomial_rings_prop_lem_2038 k.1) (h.polynomial_rings_prop_lem_2038 k.2)) (h.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 hu h₁ h₂)
theorem convex_measure_exists_lem_134 {y} (hy : FilteredRingGrading.ConvexMeasureShiftNs c.z y) (hk : FilteredRingGrading.WittSubspacePointsNs4 n n' y) : c.z' = y :=
  (c.matrix_linear_eq_lem_3368.convex_measure_lt_lem_90 hy (h.polynomial_rings_prop_lem_2038 hk)).symm
theorem abs_exists_lem_358 (hκ : κ ≠ 0) (a : ℝ) :
    c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inr ⟨_, by rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 hκ]⟩),
    Or.inr (Or.inl rfl)]
theorem integral_le_lem (hM : M.mass_2 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / κ ∧
      dist (κ⁻¹ • c.z') n' ≤ dist n (n.convex_measure_le_lem_8 ϱ) + 2 / κ := by
  have hm : PlacedTensorLiouville.mass_2 (M.Sub Unit) = 1 := hM
  have hκ' : (0 : ℝ) < κ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hκ)
  have r : dist c.z (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R) ≤ 1 := by
    have := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R)
    rwa [hm, Real.sqrt_one, mul_one, dist_comm, ← convex_measure_eq_lem_3002, ← h.z] at this
  have hc : (κ • n).convex_measure_le_lem_8 R = κ • n.convex_measure_le_lem_8 ϱ := by rw [hR, FilteredRingGrading.convex_measure_lt_lem_384 hκ]
  have l := (FilteredRingGrading.abs_integral_eq_lem_10 (L := M.Sub Unit) R).dist_le_mul ((κ • n).convex_measure_eq_lem_126 θ) (κ • n)
  have t := dist_triangle4 c.z (((κ • n).convex_measure_eq_lem_126 θ).convex_measure_le_lem_8 R) ((κ • n).convex_measure_le_lem_8 R) (κ • n)
  rw [NNReal.coe_one, one_mul, FilteredRingGrading.sqrt_abs_le_lem_10 hm, hc] at l
  rw [hc, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at t
  refine ⟨?_, ((c.matrix_linear_eq_lem_3368.smul κ⁻¹).convex_measure_eq_lem_124 h.matrix_linear_eq_lem_3368 (h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3316 h.abs_le_lem_984.2 κ⁻¹)
    fun a => (h.polynomial_rings_prop_lem_2038 h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_3640 a).smul κ⁻¹).trans_le ?_⟩
  all_goals
    rw [← inv_smul_smul₀ hκ n, CoreArithmeticNs3666.convex_measure_eq_zero_lem, inv_smul_smul₀ hκ n, NNReal.coe_inv,
      ← div_eq_inv_mul, div_le_iff₀ hκ', add_mul, div_mul_cancel₀ _ hκ'.ne']
    have := t.trans (add_le_add_left (add_le_add r (l.trans hθ)) _)
    rw [dist_comm (n.convex_measure_le_lem_8 ϱ) n] at this
    linarith
end ConvexMeasureNs2074

section h_step_hyp_35376
variable (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) {x : ℤ → M.F} {R : ℕ}
private theorem schemes_curves_eq_lem_1656 (hx : ∀ m, ConvexMeasureNs836 (x m) R) : ∃ y : M.F, ConvexMeasureNs836 y R ∧
    FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' y ∧ ∀ m t, y.step t ⊓ abs_exists_lem_108 e m = (x m).step t ⊓ abs_exists_lem_108 e m := by
  set s : ℝ → M.Sub Unit := fun a => (IsMatrixLinearLePred72 e).sup fun m => abs_exists_lem_108 e m ⊓ (x m).step a
  have h_step_hyp_56262 : ∀ a, val (s a) = ∑ m ∈ IsMatrixLinearLePred72 e, val (abs_exists_lem_108 e m ⊓ (x m).step a) :=
    fun a => abs_sum_mem_lem_46 _ fun _ => inf_le_left
  have top : ∀ a ≤ -(R : ℝ), s a = ⊤ := fun a ha => (Finset.sup_congr rfl fun m _ => by
    rw [top_unique ((hx m).2.1.ge.trans ((x m).anti ha)), inf_top_eq]).trans (matrix_linear_eq_lem_2464 e)
  have bot : ∀ a ≥ (R : ℝ) + 1, s a = ⊥ := fun a ha => (Finset.sup_eq_bot_iff _ _).2 fun m _ =>
    le_bot_iff.1 (inf_le_right.trans (((x m).anti ha).trans (hx m).2.2.le))
  have int : ∀ a, s a = s (⌈a⌉ : ℤ) := fun a => Finset.sup_congr rfl fun m _ => by
    rw [(hx m).1 a]
  refine ⟨FilteredRingGrading.convexMeasureDef_16 s (FilteredRingGrading.convex_measure_prop_of_sum_lem_54 (fun j : IsMatrixLinearLePred72 e => x j)
    (fun a b hab => Finset.sup_mono_fun fun m _ => inf_le_inf_left _ ((x m).anti hab))
    (fun a b hab => ?_) (fun a => ?_) (fun a => ?_)), ⟨int, top _ le_rfl, bot _ le_rfl⟩,
    fun a => sum_mem_lem_1382 (IsMatrixLinearLePred72 e) fun m => inf_le_left, fun m t => ?_⟩
  · simp only [Finset.sum_coe_sort (IsMatrixLinearLePred72 e) fun m => val ((x m).step a) - val ((x m).step b)]
    rw [h_step_hyp_56262, h_step_hyp_56262, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => ConvexMeasureNs2062.core_arithmetic_le_lem_1416 _ ((x m).anti hab)
  · simp only [Finset.sum_coe_sort (IsMatrixLinearLePred72 e) fun m => val ((x m).step a)]
    rw [h_step_hyp_56262]
    exact Finset.sum_le_sum fun m _ => ConvexMeasureNs2062.convex_measure_le_lem_2072 inf_le_right
  · have := Finset.sum_le_sum fun m (_ : m ∈ IsMatrixLinearLePred72 e) =>
      ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (abs_exists_lem_108 e m) (le_top : (x m).step a ≤ ⊤)
    rw [Finset.sum_sub_distrib, ← h_step_hyp_56262] at this
    simp only [inf_top_eq] at this
    rw [← abs_sum_mem_lem_46 _ fun _ => le_rfl, matrix_linear_eq_lem_2464] at this
    simp only [Finset.sum_coe_sort (IsMatrixLinearLePred72 e) fun m => mass_2 (M.Sub Unit) - val ((x m).step a)]
    exact this
  · rw [matrix_linear_mem_lem_356 (IsMatrixLinearLePred72 e) (A := fun m => abs_exists_lem_108 e m ⊓ (x m).step t) (fun m => inf_le_left)]
    split_ifs with hm
    · exact inf_comm _ _
    · rw [matrix_linear_eq_lem_9120 hm, inf_bot_eq]
theorem convex_measure_exists_lem_108 (cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z') :
    ∃ c, ConvexMeasureNs876 e c cs := by
  obtain ⟨y, hy, matrix_linear_eventually_of_submodule_lem_4, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := schemes_curves_eq_lem_1656 e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', h_eq_hyp_7692⟩ := schemes_curves_eq_lem_1656 e fun m => (cs m).convex_measure_eq_lem_2568.mono (hR m)
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs y y' := by
    refine FilteredRingGrading.abs_eq_lem_1090 (fun a b hab => ?_) ?_
    · refine matrix_linear_eq_lem_5002 (e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1740 (matrix_linear_eventually_of_submodule_lem_4 a) (ky' b)).2 (FilteredRingGrading.convex_measure_eq_zero_lem_850 _ _)
        fun m _ => ?_
      rw [bot_inf_eq, inf_inf_distrib_right, polynomial_rings_eq_of_mvpoly_poly_lem_1356, h_eq_hyp_7692, ← inf_inf_distrib_right,
        (cs m).matrix_linear_eq_lem_3368.convex_measure_eq_lem_2732 hab, bot_inf_eq]
    · rw [← FilteredRingGrading.convex_measure_eq_lem_2104, ← FilteredRingGrading.convex_measure_eq_lem_2104, sum_mem_lem_316 e.matrix_linear_eq_lem_3368.convex_measure_mem_lem_476 matrix_linear_eventually_of_submodule_lem_4,
        sum_mem_lem_316 e.matrix_linear_eq_lem_3368.convex_measure_mem_lem_476 ky', ← Finset.sum_add_distrib]
      refine (Finset.sum_eq_zero fun m _ => ?_).ge
      have IsNormNormLePred := (cs m).matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 (hk m).1 (hk m).2
      rw [top_inf_eq, matrix_linear_eq_lem_13126 (polynomial_rings_eq_of_mvpoly_poly_lem_1356 m), matrix_linear_eq_lem_13126 (h_eq_hyp_7692 m)]
      exact matrix_linear_prop_lem_1376 (cs m).matrix_linear_eq_lem_3368 IsNormNormLePred.1 IsNormNormLePred.2 m
  exact ⟨⟨y, y', R, matrix_linear_eq_lem_3368, hy⟩, ⟨matrix_linear_eventually_of_submodule_lem_4, ky'⟩, fun m t => ⟨polynomial_rings_eq_of_mvpoly_poly_lem_1356 m t, h_eq_hyp_7692 m t⟩⟩
end h_step_hyp_35376
def convexMeasureDef_248 (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (k : ℤ) : ConvexMeasureNs2026.ConvexMeasureNs20 M :=
  ⟨c.z.convex_measure_eq_lem_126 k, c.z'.convex_measure_eq_lem_126 (-k), c.R + k.natAbs, c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_126 k, c.int.convex_measure_eq_lem_126 k⟩
theorem convex_measure_prop_lem_34 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} {n n' : M.F}
    (h : FilteredRingGrading.WittSubspacePointsNs4 n n' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' c.z') (k : ℤ) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_248 c k).z ∧ FilteredRingGrading.WittSubspacePointsNs4 n n' (convexMeasureDef_248 c k).z' :=
  ⟨fun a => h.1 (a - k), fun a => h.2 (a - -k)⟩
end PlacedTensorLiouville.MatrixLinearNs370
