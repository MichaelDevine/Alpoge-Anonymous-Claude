module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure ConvexMeasureNs1480 (L : OnePoint K → CoreArithmeticNs2402 M) (Y : Set (CoreArithmeticNs2402 M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → CoreArithmeticNs2402 M), (∀ v ∈ C, y (linear_recurrence_le_lem p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) → ∀ s,
      convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L v ⊞₂ y v) (linear_recurrence_le_lem p s) =
        zmodZmodDef_106 C ω • L (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → ConvexMeasureNs1122 (L (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s')) y

structure ConvexMeasureNs14 (L : OnePoint K → CoreArithmeticNs2402 M) (Y : Set (CoreArithmeticNs2402 M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → CoreArithmeticNs2402 M), (∀ v ∈ C, y (linear_recurrence_le_lem p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) → ∀ s,
      dist (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L v ⊞₂ y v) (linear_recurrence_le_lem p s))
        (zmodZmodDef_106 C ω • L (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + zmodZmodDef_106 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |tensorLiouvilleDef_126 y (L (linear_recurrence_le_lem p s)) + tensorLiouvilleDef_126 y (L (linear_recurrence_le_lem p s'))| ≤ 2 * norm_integral_eq_of_measurable_lem y * ε

variable {p}

private theorem convex_measure_le_lem_3258 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem ConvexMeasureNs1480.core_arithmetic_prop_of_exp_lem_8 {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} (h : ∀ ε > 0, ConvexMeasureNs14 p L Y ε) : ConvexMeasureNs1480 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (convex_measure_le_lem_3258 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (convex_measure_le_lem_3258 fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem ConvexMeasureNs1480.approx {L L' : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} {ε : ℝ} (h : ConvexMeasureNs1480 p L' Y)
    (sum_ne_zero_of_abs_lem : ∀ s, dist (L' (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ ε) : ConvexMeasureNs14 p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (linear_recurrence_le_lem p t) ⊞₂ z) (a • L (linear_recurrence_le_lem p t) ⊞₂ z) ≤ a * ε := by
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ z _ z).trans ?_
    rw [dist_self, add_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    gcongr
    exact sum_ne_zero_of_abs_lem t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L' v ⊞₂ y v) (linear_recurrence_le_lem p s))).trans
      (add_le_add ((sum_eq_zero_lem_60 p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v core_arithmetic_eq_lem_15176
      simpa [hw v core_arithmetic_eq_lem_15176] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |tensorLiouvilleDef_126 y (L' (linear_recurrence_le_lem p t)) - tensorLiouvilleDef_126 y (L (linear_recurrence_le_lem p t))| ≤ norm_integral_eq_of_measurable_lem y * ε :=
      (abs_le_lem_896 _ _ _).trans (mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem t) (convex_measure_eq_zero_lem_728 y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem ConvexMeasureNs14.convex_measure_prop_lem_400 {M' : ConvexMeasureNs826.{0} K} {φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170}
    {hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A} {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)}
    {ε : ℝ} (h : ConvexMeasureNs14 p (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L v)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ '' Y) ε) : ConvexMeasureNs14 p L Y ε := by
  have iso := ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ
  have hn y : norm_integral_eq_of_measurable_lem (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ y) = norm_integral_eq_of_measurable_lem y := by
    simpa [norm_integral_eq_of_measurable_lem, ConvexMeasureNs826.convex_measure_eq_zero_lem_734] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← ConvexMeasureNs826.convex_measure_eq_zero_lem_1064, ← ConvexMeasureNs826.convex_measure_eq_lem_1150, convex_measure_prop_lem_1358, iso.dist_eq] using
      h.fibre C (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (y v)) (fun v core_arithmetic_eq_lem_15176 => ⟨_, hy v core_arithmetic_eq_lem_15176, rfl⟩) ω w hw s
  · simpa only [ConvexMeasureNs826.convex_measure_eq_lem_7356, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem ConvexMeasureNs1480.mono {L : OnePoint K → CoreArithmeticNs2402 M} {Y Y' : Set (CoreArithmeticNs2402 M)} (h : ConvexMeasureNs1480 p L Y) (le : Y' ⊆ Y) : ConvexMeasureNs1480 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v core_arithmetic_eq_lem_15176 => le (hy v core_arithmetic_eq_lem_15176), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem convex_measure_lt_of_zmod_lem_10 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    zmodZmodDef_106 C (fun v => p ^ j * ω v) = p ^ j * zmodZmodDef_106 C ω ∧
      (0 < zmodZmodDef_106 C ω → zmodZmodDef_230 C (fun v => p ^ j * ω v) = zmodZmodDef_230 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := convex_measure_lt_lem_240 (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem ConvexMeasureNs1480.core_arithmetic_ne_zero_lem_4 {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} (h : ConvexMeasureNs1480 p L Y) (j : ℕ) :
    ConvexMeasureNs1480 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).abs_eq_lem_10 c⟩
  obtain ⟨d, f⟩ := convex_measure_lt_of_zmod_lem_10 (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v core_arithmetic_eq_lem_15176 => by rw [hw v core_arithmetic_eq_lem_15176, mul_comm]) s]
  rcases eq_zero_or_pos (zmodZmodDef_106 C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
