module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoEq522
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs166

theorem convex_measure_eq_zero_lem_316 (s : OnePoint K) (z : M.F) : ConvexMeasureNs1758.convex_measure_le_lem_46 s z (⊥ : ConvexMeasureNs1758 Λ M) = 0 := by
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]
theorem convex_measure_eq_zero_lem_480 (s : OnePoint K) (z : M.F) : ConvexMeasureNs1758.convex_measure_le_lem_46 s z (⊤ : ConvexMeasureNs1758 Λ M) = z.integrable_integral_eq_of_tendsto_lem := by
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
theorem convex_measure_eq_lem_2130 (s : OnePoint K) (z : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (FilteredRingGrading.propIndicator x) = ConvexMeasureNs1758.convex_measure_le_lem_46 s z x :=
  FilteredRingGrading.convex_measure_le_lem_1768 (convex_measure_eq_zero_lem_316 s z) x
theorem convex_measure_lt_lem_58 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (a • ξ) = a * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ :=
  FilteredRingGrading.abs_lt_lem_48 (convex_measure_eq_zero_lem_316 s z) a ξ

omit [Infinite K] in
def convexMeasureDef_590 (c : CoreArithmeticNs2430 M) (a : ℝ) (ha : 0 < a) : CoreArithmeticNs2430 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun _ => mem_range_self _)
  deg _ := c.deg _
  anti _ _ h := c.anti (div_le_div_of_nonneg_right h ha.le)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, div_le_div_of_nonneg_right ht.2 ha.le⟩⟩
    rw [lt_div_iff₀ ha, sub_mul, div_mul_cancel₀ _ ha.ne']
    exact ht.1
  low := c.low.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩
  high := c.high.elim fun b h => ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', h]⟩

theorem convex_measure_eq_lem_1408 (c : CoreArithmeticNs2430 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (convexMeasureDef_590 c a ha).convexMeasureDef_74 Λ f = a • c.convexMeasureDef_74 Λ f :=
  FilteredRingGrading.ext (funext fun b => (FilteredRingGrading.convex_measure_eq_lem_7182 ha.ne' (c.convexMeasureDef_74 Λ f) b).symm)

omit [Infinite K] in
def convexMeasureDef_604 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : CoreArithmeticNs2430 M where
  step a := if a ≤ 0 then MatrixLinearNs1896.const ⊤ else if a ≤ 1 then 𝔟 else MatrixLinearNs1896.const ⊥
  fin := (toFinite {MatrixLinearNs1896.const ⊤, 𝔟, MatrixLinearNs1896.const ⊥}).subset (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by split_ifs; exacts [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1, h, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : MatrixLinearNs1896 M, 𝔠 ≤ MatrixLinearNs1896.const ⊤ := fun 𝔠 e => le_top.trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).ge
    have bot : ∀ 𝔠 : MatrixLinearNs1896 M, MatrixLinearNs1896.const ⊥ ≤ 𝔠 := fun 𝔠 e => (MatrixLinearNs1896.convex_measure_eq_lem_694 e).le.trans bot_le
    dsimp only
    split_ifs <;> first | exact top _ | exact bot _ | exact le_rfl | linarith
  left a := by
    rcases le_or_gt a 0 with h₀ | h₀
    · exact ⟨1, one_pos, fun t ht => by rw [ite_eq_left h₀, ite_eq_left (ht.2.trans h₀)]⟩
    rcases le_or_gt a 1 with h₁ | h₁
    · refine ⟨a, h₀, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_left h₁, ite_eq_right (by linarith [ht.1]), ite_eq_left (ht.2.trans h₁)]
    · refine ⟨a - 1, sub_pos.2 h₁, fun t ht => ?_⟩
      rw [ite_eq_right h₀.not_ge, ite_eq_right h₁.not_ge, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1])]
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

theorem convex_measure_eq_lem_1582 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    (convexMeasureDef_604 𝔟 h).convexMeasureDef_74 Λ f = FilteredRingGrading.propIndicator (ConvexMeasureNs1758.gen Λ f 𝔟 h) := by
  refine ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => FilteredRingGrading.ext (funext fun a => ?_)
  change MatrixLinearNs1896.convex_measure_eq_lem_120 (if a ≤ 0 then MatrixLinearNs1896.const ⊤ else if a ≤ 1 then 𝔟 else MatrixLinearNs1896.const ⊥) _ =
    ((FilteredRingGrading.propIndicator (ConvexMeasureNs1758.gen Λ f 𝔟 h)).step a).1 s
  rw [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  exacts [(MatrixLinearNs1896.convex_measure_eq_lem_1444 ..).trans (ConvexMeasureNs1758.convex_measure_eq_lem_468 s).symm, rfl, (MatrixLinearNs1896.convex_measure_eq_lem_1444 ..).trans (ConvexMeasureNs1758.convex_measure_eq_lem_3132 s).symm]

variable (c c' : CoreArithmeticNs2430 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem lin_indep_det_exists_of_matrix_lem : (matrixDef_26 s).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero
omit [Infinite K] in
private theorem core_arithmetic_le_lem_6550 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 f)

private theorem convex_measure_eq_lem_6368 : c.convex_measure_le_lem_46 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) = Λ.Q f * ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, mul_div_cancel₀ _ (core_arithmetic_le_lem_6550 f).ne']

private theorem convex_measure_eq_lem_5216 : √(c.convexMeasureDef_492 c) = norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) := by
  rw [← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c c f, convex_measure_eq_zero_lem_266, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

private theorem convex_measure_eq_lem_3128 : c.matrixDef_626 c' = dist (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) := by
  rw [CoreArithmeticNs2430.matrixDef_626, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c c f, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c' c' f,
    ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c c' f, convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266, ← abs_le_lem_16, Real.sqrt_sq dist_nonneg]

private theorem abs_eq_lem_240 : c.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s))) = (c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1782]
  rcases matrix_linear_iff_lem_802 (Λ.matrix_linear_exists_of_poly_lem f s) with e | e
  · rw [e]
  · refine FilteredRingGrading.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).convex_measure_le_lem_1786 _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_eq_lem_268 :
    Tendsto (fun v : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 v))) cofinite (𝓝 (tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (c.convexMeasureDef_74 Λ f))) := by
  have := (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (c.convexMeasureDef_74 Λ f)).comp
    (Function.LeftInverse.injective (Λ.abs_eq_lem_716 f)).tendsto_cofinite
  simpa only [Function.comp_def, ConvexMeasureNs1422.convex_measure_eq_lem_5472, CoreArithmeticNs2430.convex_measure_eq_lem_1782, Λ.abs_eq_lem_716] using this

theorem abs_le_lem_2318 : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) + tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z') (c.convexMeasureDef_74 Λ f) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ z') (c.convexMeasureDef_74 Λ f) := by
  have := c.matrix_linear_le_of_tendsto_lem_6 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) (Λ.Q f • z') (tendsto_eq_lem_268 (Λ := Λ) c f _)
  rw [← convex_measure_eq_lem_5054, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_1146, ← mul_add] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

theorem convex_measure_le_lem_3824 : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) ≤ tensorLiouvilleDef_126 z ((c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s) := by
  have := c.convex_measure_le_lem_3826 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z)
  rw [convex_measure_eq_lem_6368, abs_eq_lem_240, convex_measure_eq_lem_1146] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

theorem convex_measure_le_lem_2564 : (ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f)) -
    (ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c'.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c'.convexMeasureDef_74 Λ f)) ≤ dist z z' * dist (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) := by
  have := c.matrix_linear_le_lem_486 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_3128 (Λ := Λ) c c' f, ← mul_sub, ← mul_sub, ← mul_sub,
    mul_assoc] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

theorem convex_measure_le_lem_3944 : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f) ≤ dist z z' * norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) := by
  have := c.matrix_linear_le_lem_2242 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) (Λ.Q f • z')
  rw [convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_5216 (Λ := Λ) c f, ← mul_sub, mul_assoc] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

theorem convex_measure_eq_lem_1896 : IsConvexMeasureLePred68 fun z => ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) := fun z z' t ht => by
  have := c.matrix_linear_eq_lem_7412 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) (Λ.Q f • z') t ht
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5964 _ _ _ ht, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, mul_left_comm, mul_left_comm t, ← mul_add] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

theorem convex_measure_le_lem_2648 : tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) ^ 2 -
    2 * (ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f))) * norm_integral_eq_of_measurable_lem (c'.convexMeasureDef_74 Λ f) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c'.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c'.convexMeasureDef_74 Λ f) := by
  have := (convexMeasureDef_590 c (Λ.Q f) (Λ.core_arithmetic_le_lem_6550 f)).matrix_linear_le_lem_1874 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_5216 (Λ := Λ) c' f, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) _ _ f,
    ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) _ _ f, convex_measure_eq_lem_1408 c (Λ.core_arithmetic_le_lem_6550 f), convex_measure_lt_lem_58, convex_measure_lt_lem_58, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6884,
    convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_zero_lem] at this
  have root : ∀ d n u v : ℝ, √((Λ.Q f * d) ^ 2 + (Λ.Q f * n) ^ 2 - 2 * (Λ.Q f * (Λ.Q f * u) - Λ.Q f * (Λ.Q f * v))) =
      Λ.Q f * √(d ^ 2 + n ^ 2 - 2 * (u - v)) := fun d n u v => by
    rw [← Real.sqrt_sq (core_arithmetic_le_lem_6550 (Λ := Λ) f).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (core_arithmetic_le_lem_6550 f).le]
    congr 1
    ring
  rw [root, mul_assoc, ← mul_sub, ← mul_sub] at this
  exact le_of_mul_le_mul_left this (core_arithmetic_le_lem_6550 f)

end ConvexMeasureNs166
end ConvexMeasureNs2026
end PlacedTensorLiouville
