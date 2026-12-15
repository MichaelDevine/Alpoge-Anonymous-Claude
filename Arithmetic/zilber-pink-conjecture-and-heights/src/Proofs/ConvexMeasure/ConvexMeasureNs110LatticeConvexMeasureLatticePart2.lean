module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
open CoreArithmeticNs3666 CoreArithmeticNs176

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

def ConvexMeasureLatticeNs2 (z b : FilteredRingGrading L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem convex_measure_eq_lem_5194 (A : ℝ≥0) (x : FilteredRingGrading L) : ConvexMeasureLatticeNs2 (x.convex_measure_le_lem_8 A) x := by
  intro a; rw [FilteredRingGrading.convex_measure_le_lem_2954]; split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem ConvexMeasureLatticeNs2.polynomial_rings_prop_lem_2038 {z b n n' : FilteredRingGrading L} (h : ConvexMeasureLatticeNs2 z b) (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    (hb : FilteredRingGrading.WittSubspacePointsNs4 n n' b) : FilteredRingGrading.WittSubspacePointsNs4 n n' z := by
  intro a; obtain ⟨k₀, k₁, -⟩ := hn.abs_subset_lem_22
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [k₁, k₀, hb t]

theorem convex_measure_prop_lem_1466 {z z' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : FilteredRingGrading.ConvexMeasureShiftNs2 z z' A := by
  refine (h.convex_measure_iff_lem_22 A).2 fun a ha => ?_
  have c := h.convex_measure_prop_lem_14 ha
  rcases hA a with l | l
  · rw [inf_eq_left.2 l, sup_eq_left.2 inf_le_left]
  rw [inf_eq_right.2 l]
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le l inf_le_left) ?_).symm
  have m₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (z.step a) (A ⊓ z'.step (-a))
  rw [← inf_assoc, inf_eq_left.2 l, c.inf_eq_bot, CoreArithmeticExtendNs4.val_bot] at m₁
  have m₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (z.step a) (z'.step (-a))
  rw [c.sup_eq_top, c.inf_eq_bot, CoreArithmeticExtendNs4.val_bot] at m₂
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 A (z'.step (-a)), ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_top : A ⊔ z'.step (-a) ≤ ⊤)]

theorem convex_measure_le_lem_1740 {x : FilteredRingGrading L} {B : ℝ} (hx : FilteredRingGrading.ConvexMeasureNs78 x B) (y : FilteredRingGrading L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  refine ⟨?_, FilteredRingGrading.convex_measure_le_lem_646 (z := y.convex_measure_eq_lem_126 B) (fun a b => ?_) s⟩
  · have e := FilteredRingGrading.convex_measure_le_lem_2472 x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at e
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]; rcases le_or_gt a B with l | l
  · exact inf_le_right.trans (y.anti (by linarith))
  · rw [hx.high a l, bot_inf_eq]; exact bot_le

theorem convex_measure_eq_lem_5682 {z z' w : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs z z') (hw : FilteredRingGrading.ConvexMeasureShiftNs z w) (hk : FilteredRingGrading.WittSubspacePointsNs4 z z' w) :
    w = z' := h.witt_subspace_prop_lem_2 hk h.convex_measure_eq_lem_1652 (Eq.trans hw.symm (Eq.symm h.symm))

theorem convex_measure_eq_lem_4286 {b b' z z' : FilteredRingGrading L} (hb : FilteredRingGrading.ConvexMeasureShiftNs b b') (hz : FilteredRingGrading.ConvexMeasureShiftNs z z') (h : FilteredRingGrading.WittSubspacePointsNs4 b b' z')
    (h' : FilteredRingGrading.WittSubspacePointsNs4 z z' b) : dist z' b' = dist z b := by
  have e₁ := (hb.polynomial_rings_iff_lem_330 z').1 h; have e₂ := (hz.polynomial_rings_iff_lem_330 b).1 h'
  obtain ⟨n₁, -, -⟩ := convex_measure_eq_lem_916 hb; obtain ⟨n₂, -, -⟩ := convex_measure_eq_lem_916 hz
  simp only [tensorLiouvilleDef_126, dist_comm b, n₁, n₂] at e₁ e₂
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem convex_measure_lt_lem_226 {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : FilteredRingGrading L) :
    (k • x).convex_measure_le_lem_8 (k * A) = k • x.convex_measure_le_lem_8 A := by
  have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 hk, NNReal.coe_mul, div_le_iff₀ hk', neg_mul,
    mul_comm (A : ℝ)]
end Lattice

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureLatticeNs2.convex_measure_eq_lem_5296 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {x b z : M.F} (h : ConvexMeasureLatticeNs2 z b)
    (hx : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 b) ≤ tensorLiouvilleDef_126 x b) : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 z) = tensorLiouvilleDef_126 x z := by
  have l := FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ hx
  rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.convex_measure_eq_lem_4326 x z (μ := FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 z)) fun s t => ?_]
  simp only [FilteredRingGrading.tendsto_eq_lem_66, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]; rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
  · simp only [d.convex_measure_eq_lem_4392, inf_top_eq]; exact d.matrix_linear_eq_lem_8036 Unit _
  · simp only [d.matrix_eq_lem_420, inf_bot_eq, CoreArithmeticExtendNs4.val_bot]
  have := congrArg (fun μ : Measure (ℝ × ℝ) => μ.real (Set.Ici s ×ˢ Set.Ici r)) l
  simp only [FilteredRingGrading.tendsto_eq_lem_66] at this; exact this

theorem ConvexMeasureLatticeNs2.core_arithmetic_le_of_poly_lem_2 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {b z : M.F} (h : ConvexMeasureLatticeNs2 z b) :
    ConvexMeasureLatticeNs2 (d.convexMeasureDef_370 z) (d.convexMeasureDef_370 b) := by
  intro a; simp only [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]; rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [.inl (d.convex_measure_eq_lem_4392 Unit), .inr (.inl d.matrix_eq_lem_420), .inr (.inr ⟨t, rfl⟩)]

theorem convex_measure_prop_lem_106 (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x')
    (e : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') ≤ tensorLiouvilleDef_126 x x') : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← convex_measure_eq_lem_5672 d e, h, d.convex_measure_eq_zero_lem_500]

section CoreArithmeticNs3258
variable {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 c V V')
include h

theorem convex_measure_prop_lem_1612 {x x' : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs x x') (hk : FilteredRingGrading.WittSubspacePointsNs4 x x' V) :
    FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') (c.convexMeasureDef_370 V) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') V' := by
  have o : FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 x') := c.convex_measure_prop_lem_1818 ho (h.convex_measure_eq_lem_4656 (by
    rw [show x ⊞₂ x' = 0 from ho, convex_measure_eq_zero_lem_128, (ho.polynomial_rings_iff_lem_330 V).1 hk]))
  have k := (convex_measure_eq_lem_402 c o hk).1
  have e₁ := (h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 x); have e₂ := (h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 x')
  have e₃ := (o.polynomial_rings_iff_lem_330 _).1 k
  refine ⟨o, k, (o.polynomial_rings_iff_lem_330 _).2 ?_⟩
  rw [convex_measure_eq_lem_500 (c.convexMeasureDef_370 V), convex_measure_eq_lem_500 (c.convexMeasureDef_370 V)] at e₃; rw [convex_measure_eq_lem_500 V', convex_measure_eq_lem_500 V']; linarith

theorem convex_measure_eq_lem_4538 {W : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs V W) : c.convexMeasureDef_370 W = V' :=
  convex_measure_eq_lem_5682 h.matrix_linear_eq_lem_3368 (convex_measure_prop_lem_1612 h ho ho.convex_measure_eq_lem_3640).1 (h.polynomial_rings_prop_lem_2038 W)
end CoreArithmeticNs3258

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs110
