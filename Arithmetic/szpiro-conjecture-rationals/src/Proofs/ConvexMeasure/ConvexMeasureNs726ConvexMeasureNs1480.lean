module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512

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

private theorem convex_measure_le_lem_3258 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem ConvexMeasureNs1480.core_arithmetic_prop_of_exp_lem_8 {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} (h : ∀ ε > 0, ConvexMeasureNs14 p L Y ε) : ConvexMeasureNs1480 p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (convex_measure_le_lem_3258 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (convex_measure_le_lem_3258 fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem ConvexMeasureNs1480.approx {L L' : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} {ε : ℝ} (h : ConvexMeasureNs1480 p L' Y)
    (sum_ne_zero_of_abs_lem : ∀ s, dist (L' (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ ε) : ConvexMeasureNs14 p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (linear_recurrence_le_lem p v) ⊞₂ z) (a • L (linear_recurrence_le_lem p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (convex_measure_eq_lem_7224 _ _ _ _).trans (by rw [dist_self, add_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem]; gcongr; exact sum_ne_zero_of_abs_lem v)
    have IsSumZmodLePred8 := sum_eq_zero_lem_60 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (linear_recurrence_le_lem p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at IsSumZmodLePred8
    refine (dist_triangle_left _ _ _).trans (add_le_add (IsSumZmodLePred8.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => hw v core_arithmetic_eq_lem_15176 ▸ box _ _ _
  par y hy s s' ne := by
    have IsSumZmodLePred8 : ∀ v, |tensorLiouvilleDef_126 y (L' (linear_recurrence_le_lem p v)) - tensorLiouvilleDef_126 y (L (linear_recurrence_le_lem p v))| ≤ norm_integral_eq_of_measurable_lem y * ε := fun v =>
      (abs_le_lem_896 _ _ _).trans (mul_le_mul_of_nonneg_left (sum_ne_zero_of_abs_lem v) (convex_measure_eq_zero_lem_728 y))
    have zero : tensorLiouvilleDef_126 y (L' (linear_recurrence_le_lem p s)) + tensorLiouvilleDef_126 y (L' (linear_recurrence_le_lem p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (IsSumZmodLePred8 s), abs_le.1 (IsSumZmodLePred8 s')]

theorem ConvexMeasureNs14.convex_measure_prop_lem_400 {M' : ConvexMeasureNs826.{0} K} {φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170}
    {hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M') (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A} {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)}
    {ε : ℝ} (h : ConvexMeasureNs14 p (fun v => ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ (L v)) (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ '' Y) ε) : ConvexMeasureNs14 p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).dist_eq]
    simp only [← convex_measure_prop_lem_1358, ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]
    exact h.fibre C _ (fun v core_arithmetic_eq_lem_15176 => ⟨_, hy v core_arithmetic_eq_lem_15176, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [ConvexMeasureNs826.convex_measure_eq_lem_7356, ConvexMeasureNs826.convex_measure_eq_lem_7356, norm_integral_eq_of_measurable_lem, ← ConvexMeasureNs826.convex_measure_eq_zero_lem_734 φ hφ, (ConvexMeasureNs826.convex_measure_eq_lem_3730 φ hφ).dist_eq] at this

theorem ConvexMeasureNs1480.mono {L : OnePoint K → CoreArithmeticNs2402 M} {Y Y' : Set (CoreArithmeticNs2402 M)} (h : ConvexMeasureNs1480 p L Y) (le : Y' ⊆ Y) : ConvexMeasureNs1480 p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v core_arithmetic_eq_lem_15176 => le (hy v core_arithmetic_eq_lem_15176), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem convex_measure_lt_of_zmod_lem_10 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    zmodZmodDef_106 C (fun v => p ^ j * ω v) = p ^ j * zmodZmodDef_106 C ω ∧
      (0 < zmodZmodDef_106 C ω → zmodZmodDef_230 C (fun v => p ^ j * ω v) = zmodZmodDef_230 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨abelian_heights_eq_lem_3072, line⟩ := convex_measure_lt_lem_240 C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [abelian_heights_eq_lem_3072, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem ConvexMeasureNs1480.core_arithmetic_ne_zero_lem_4 {L : OnePoint K → CoreArithmeticNs2402 M} {Y : Set (CoreArithmeticNs2402 M)} (h : ConvexMeasureNs1480 p L Y) (j : ℕ) :
    ConvexMeasureNs1480 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨abelian_heights_eq_lem_3072, line⟩ := convex_measure_lt_of_zmod_lem_10 C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at abelian_heights_eq_lem_3072 line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v core_arithmetic_eq_lem_15176 => by rw [hw v core_arithmetic_eq_lem_15176]) s, abelian_heights_eq_lem_3072, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (zmodZmodDef_106 C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).abs_eq_lem_10 _
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
