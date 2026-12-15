module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def ConvexMeasureLatticeNs2 (z b : FilteredRingGrading L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem convex_measure_eq_lem_5194 (A : ℝ≥0) (x : FilteredRingGrading L) : ConvexMeasureLatticeNs2 (x.convex_measure_le_lem_8 A) x := fun a => by
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem ConvexMeasureLatticeNs2.polynomial_rings_prop_lem_2038 {z b n n' : FilteredRingGrading L} (h : ConvexMeasureLatticeNs2 z b) (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hb : FilteredRingGrading.WittSubspacePointsNs4 n n' b) :
    FilteredRingGrading.WittSubspacePointsNs4 n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.abs_subset_lem_22.2.1, hn.abs_subset_lem_22.1, hb t]

theorem convex_measure_prop_lem_1466 {z z' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' A := by
  refine (h.convex_measure_iff_lem_22 A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.convex_measure_prop_lem_14 ha).sup_eq_top, top_inf_eq]

theorem convex_measure_le_lem_1740 {x : FilteredRingGrading L} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) (y : FilteredRingGrading L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := FilteredRingGrading.convex_measure_le_lem_2472 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine FilteredRingGrading.convex_measure_le_lem_646 (z := y.convex_measure_eq_lem_126 B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem convex_measure_eq_lem_5682 {z z' w : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs z z') (hw : FilteredRingGrading.ConvexMeasureShiftNs z w) (hk : FilteredRingGrading.WittSubspacePointsNs4 z z' w) : w = z' :=
  h.witt_subspace_prop_lem_2 hk h.convex_measure_eq_lem_1652 ((convex_measure_eq_lem_5090 _ _).trans (hw.trans ((convex_measure_eq_lem_5090 _ _).trans h).symm))

theorem convex_measure_eq_lem_4286 {b b' z z' : FilteredRingGrading L} (hb : FilteredRingGrading.ConvexMeasureShiftNs b b') (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (h : FilteredRingGrading.WittSubspacePointsNs4 b b' z')
    (h' : FilteredRingGrading.WittSubspacePointsNs4 z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.polynomial_rings_iff_lem_330 _).1 h
  have h₂ := (hz.polynomial_rings_iff_lem_330 _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [abs_le_lem_16, abs_le_lem_16, (convex_measure_eq_lem_916 hb).1, (convex_measure_eq_lem_916 hz).1, convex_measure_eq_lem_500 z b]
  rw [convex_measure_eq_lem_500 b z'] at h₂
  linarith

theorem convex_measure_lt_lem_226 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : FilteredRingGrading L) : (k • x).convex_measure_le_lem_8 (k * A) = k • x.convex_measure_le_lem_8 A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 hk, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureLatticeNs2.convex_measure_eq_lem_5296 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {x b z : M.F} (h : ConvexMeasureLatticeNs2 z b)
    (hx : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b) : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 z) = tensorLiouvilleDef_126 x z := by
  have law : FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 b) = FilteredRingGrading.complex_analytic_eq_lem_698 x b := FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ hx
  have matrix_linear_le_lem_2468 : FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 z) = FilteredRingGrading.complex_analytic_eq_lem_698 x z := FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun s t => by
    rw [FilteredRingGrading.tendsto_eq_lem_66, d.convex_measure_eq_lem_1106, d.convex_measure_eq_lem_1106]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.convex_measure_eq_lem_4392, inf_top_eq, inf_top_eq]
      exact (d.matrix_linear_eq_lem_8036 Unit _).symm
    · rw [d.matrix_eq_lem_420, inf_bot_eq, inf_bot_eq, CoreArithmeticExtendNs4.val_bot, CoreArithmeticExtendNs4.val_bot]
    · rw [← FilteredRingGrading.tendsto_eq_lem_66, ← law, FilteredRingGrading.tendsto_eq_lem_66, d.convex_measure_eq_lem_1106, d.convex_measure_eq_lem_1106]
  rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, matrix_linear_le_lem_2468]

theorem ConvexMeasureLatticeNs2.core_arithmetic_le_of_poly_lem_2 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {b z : M.F} (h : ConvexMeasureLatticeNs2 z b) : ConvexMeasureLatticeNs2 (d.convexMeasureDef_370 z) (d.convexMeasureDef_370 b) := fun a => by
  rw [d.convex_measure_eq_lem_1106]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.convex_measure_eq_lem_4392 Unit), .inr (.inl d.matrix_eq_lem_420), .inr (.inr ⟨r, rfl⟩)]

theorem convex_measure_prop_lem_106 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (e : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') ≤ tensorLiouvilleDef_126 x x') :
    FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') :=
  convex_measure_eq_zero_lem_138 (by rw [d.convex_measure_eq_lem_6048, d.convex_measure_eq_lem_6048, (convex_measure_eq_lem_916 h).1]) (by rw [d.convex_measure_eq_lem_6048, ← (convex_measure_eq_lem_916 h).2.1]; exact e)

section CoreArithmeticNs3258
variable {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 c V V')
include h

theorem convex_measure_prop_lem_1612 {x x' : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hk : FilteredRingGrading.WittSubspacePointsNs4 x x' V) : FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') ∧
    FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') (c.convexMeasureDef_370 V) ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') :=
    c.convex_measure_prop_lem_1818 ho (h.convex_measure_eq_lem_4656 (by rw [zero, convex_measure_eq_zero_lem_128, (ho.polynomial_rings_iff_lem_330 _).1 hk]))
  have abs_le_lem_984 := (convex_measure_eq_lem_402 c matrix_linear_eq_lem_3368 hk).1
  refine ⟨matrix_linear_eq_lem_3368, abs_le_lem_984, (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 ?_⟩
  have h₁ := (h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 x)
  have h₂ := (h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 x')
  have h₃ := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 abs_le_lem_984
  rw [convex_measure_eq_lem_500 V', convex_measure_eq_lem_500 V']
  rw [convex_measure_eq_lem_500 (c.convexMeasureDef_370 V), convex_measure_eq_lem_500 (c.convexMeasureDef_370 V)] at h₃
  linarith

theorem convex_measure_eq_lem_4538 {W : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs V W) : c.convexMeasureDef_370 W = V' :=
  convex_measure_eq_lem_5682 h.matrix_linear_eq_lem_3368 (convex_measure_prop_lem_1612 h ho ho.convex_measure_eq_lem_3640).1 (h.polynomial_rings_prop_lem_2038 W)
end CoreArithmeticNs3258

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
