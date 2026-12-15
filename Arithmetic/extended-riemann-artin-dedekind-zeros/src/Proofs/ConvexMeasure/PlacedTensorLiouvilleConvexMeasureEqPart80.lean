module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralLePart2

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
  rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.abs_eq_zero_lem_96, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul]
theorem convex_measure_eq_lem_2130 (s : OnePoint K) (z : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (FilteredRingGrading.propIndicator x) = ConvexMeasureNs1758.convex_measure_le_lem_46 s z x :=
  FilteredRingGrading.convex_measure_le_lem_1768 (convex_measure_eq_zero_lem_316 s z) x
theorem convex_measure_lt_lem_58 (s : OnePoint K) (z : M.F) (a : ℝ≥0) (ξ : ConvexMeasureNs1422 Λ M) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (a • ξ) = a * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ :=
  FilteredRingGrading.abs_lt_lem_48 (convex_measure_eq_zero_lem_316 s z) a ξ

omit [Infinite K] in
def convexMeasureDef_590 (c : CoreArithmeticNs2430 M) (a : ℝ) (ha : 0 < a) : CoreArithmeticNs2430 M where
  step b := c.step (b / a)
  fin := c.fin.subset (range_subset_iff.2 fun b => ⟨b / a, rfl⟩)
  deg _ := c.deg _
  anti _ _ h := c.anti ((div_le_div_iff_of_pos_right ha).2 h)
  left b := by
    obtain ⟨ε, hε, h⟩ := c.left (b / a)
    refine ⟨ε * a, mul_pos hε ha, fun t ht => h _ ⟨?_, (div_le_div_iff_of_pos_right ha).2 ht.2⟩⟩
    rw [show b / a - ε = (b - ε * a) / a by field_simp]
    exact (div_lt_div_iff_of_pos_right ha).2 ht.1
  low := by
    obtain ⟨b, hb⟩ := c.low
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩
  high := by
    obtain ⟨b, hb⟩ := c.high
    exact ⟨b * a, by rw [mul_div_cancel_right₀ _ ha.ne', hb]⟩

theorem convex_measure_eq_lem_1408 (c : CoreArithmeticNs2430 M) {a : ℝ≥0} (ha : 0 < a) (f : ℕ) :
    (convexMeasureDef_590 c a ha).convexMeasureDef_74 Λ f = a • c.convexMeasureDef_74 Λ f :=
  FilteredRingGrading.ext (funext fun b => by
    simp only [CoreArithmeticNs2430.convexMeasureDef_74, ConvexMeasureRingNs.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_eq_lem_7182 ha.ne']
    rfl)

omit [Infinite K] in
def convexMeasureDef_604 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) : CoreArithmeticNs2430 M where
  step a := if a ≤ 0 then MatrixLinearNs1896.const ⊤ else if a ≤ 1 then 𝔟 else MatrixLinearNs1896.const ⊥
  fin := (toFinite ({MatrixLinearNs1896.const (⊤ : M.Sub Unit), 𝔟, MatrixLinearNs1896.const ⊥} : Set (MatrixLinearNs1896 M))).subset
    (range_subset_iff.2 fun a => by split_ifs <;> simp)
  deg a := by
    split_ifs
    exacts [(MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1, h, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1]
  anti a b hab := by
    have top : ∀ 𝔠 : MatrixLinearNs1896 M, 𝔠 ≤ MatrixLinearNs1896.const (⊤ : M.Sub Unit) := fun 𝔠 => MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by
      rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]
      exact le_top
    have bot : ∀ 𝔠 : MatrixLinearNs1896 M, MatrixLinearNs1896.const (⊥ : M.Sub Unit) ≤ 𝔠 := fun 𝔠 => MatrixLinearNs1896.convex_measure_iff_lem.2 fun e => by
      rw [MatrixLinearNs1896.convex_measure_eq_lem_694]
      exact bot_le
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact top _ | exact bot _ | (exfalso; linarith)
  left a := by
    refine ⟨if a ≤ 0 then 1 else if a ≤ 1 then a else a - 1, by split_ifs <;> linarith,
      fun t ht => ?_⟩
    obtain ⟨h₁, h₂⟩ := ht
    split_ifs at h₁ ⊢ <;> first | rfl | (exfalso; linarith)
  low := ⟨0, ite_eq_left le_rfl⟩
  high := ⟨2, by rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]⟩

omit [Infinite K] in
private theorem sum_prod_eq_lem_94 {f : ℕ} {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (e : 𝔟 = h_step_hyp_22880) (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    ConvexMeasureNs1758.gen Λ f 𝔟 h = ConvexMeasureNs1758.gen Λ f h_step_hyp_22880 h' := by subst e; rfl

theorem convex_measure_eq_lem_1582 (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) (f : ℕ) :
    (convexMeasureDef_604 𝔟 h).convexMeasureDef_74 Λ f = FilteredRingGrading.propIndicator (ConvexMeasureNs1758.gen Λ f 𝔟 h) := by
  have IsAbelianHeightsLePred24 : ∀ (S : M.Sub Unit) (hS : (MatrixLinearNs1896.const S).ConvexMeasureNs128),
      ConvexMeasureNs1758.gen Λ f (MatrixLinearNs1896.const S) hS = ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ S :=
    fun S _ => ConvexMeasureNs1758.ext fun _ => MatrixLinearNs1896.convex_measure_eq_lem_1444 S _
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp only [CoreArithmeticNs2430.convexMeasureDef_74, ConvexMeasureRingNs.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs with h₀ h₁
  · rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ← IsAbelianHeightsLePred24 _ (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1]
    exact sum_prod_eq_lem_94 (ite_eq_left h₀) _ _
  · exact sum_prod_eq_lem_94 ((ite_eq_right h₀).trans (ite_eq_left h₁)) _ _
  · rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616, ← IsAbelianHeightsLePred24 _ (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1]
    exact sum_prod_eq_lem_94 ((ite_eq_right h₀).trans (ite_eq_right h₁)) _ _

variable (c c' : CoreArithmeticNs2430 M) (f : ℕ) (s : OnePoint K) (z z' : M.F)

omit [Infinite K] in
private theorem lin_indep_det_exists_of_matrix_lem (t : OnePoint K) : (matrixDef_26 t).det ≠ 0 := by
  rw [det_ne_zero_lem_108]
  exact one_ne_zero

omit [Infinite K] in
private theorem convex_measure_lt_lem_396 : (0 : ℝ) < Λ.Q f := NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 f)

private theorem convex_measure_eq_lem_6368 (c : CoreArithmeticNs2430 M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    c.convex_measure_le_lem_46 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s)) (Λ.Q f • z) = Λ.Q f * ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1866, mul_div_cancel₀ _ (convex_measure_lt_lem_396 f).ne']

private theorem convex_measure_eq_lem_5216 (c : CoreArithmeticNs2430 M) (f : ℕ) : √(c.convexMeasureDef_492 c) = norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) := by
  rw [← CoreArithmeticNs2430.convex_measure_eq_lem_408 c c f, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

private theorem convex_measure_eq_lem_3128 : c.matrixDef_626 c' = dist (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) := by
  rw [CoreArithmeticNs2430.matrixDef_626, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c c f, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c' c' f,
    ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) c c' f, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.abs_le_lem_16,
    Real.sqrt_sq dist_nonneg]

private theorem abs_eq_lem_240 : c.convex_measure_eq_lem_120 (matrixMatrixDef_62 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem f s))) = (c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s := by
  rw [CoreArithmeticNs2430.convex_measure_eq_lem_1782]
  rcases matrix_linear_iff_lem_802 (Λ.matrix_linear_exists_of_poly_lem f s) with e | e
  · rw [e]
  · rw [e]
    refine FilteredRingGrading.ext (funext fun a => ?_)
    simp only [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
    rw [← neg_one_smul K (IsConvexMeasureExistsPred2 _)]
    exact (c.step a).convex_measure_le_lem_1786 _ (neg_ne_zero.2 one_ne_zero)

private theorem tendsto_eq_lem_268 :
    Tendsto (fun v : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 v))) cofinite
      (𝓝 (tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (c.convexMeasureDef_74 Λ f))) := by
  have lim : Tendsto (fun v => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f v)))) cofinite
      (𝓝 (tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (c.convexMeasureDef_74 Λ f))) :=
    (ConvexMeasureNs1422.tendsto_eq_lem_522 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) (c.convexMeasureDef_74 Λ f)).congr fun v => by
      rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, CoreArithmeticNs2430.convex_measure_eq_lem_1782]
  have ne : (cofinite : Filter (OnePoint K)).NeBot :=
    @cofinite_neBot _ (Infinite.of_injective ((↑) : K → OnePoint K) OnePoint.coe_injective)
  have inj : Function.Injective (Λ.matrix_linear_exists_of_poly_lem f) :=
    Function.LeftInverse.injective (g := Λ.up f) (Λ.abs_eq_lem_736 f)
  obtain ⟨r, hr⟩ := c.tendsto_exists_lem_30 z
  rwa [tendsto_nhds_unique' ne (hr.comp inj.tendsto_cofinite) lim] at hr

theorem abs_le_lem_2318 :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) + tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z') (c.convexMeasureDef_74 Λ f) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 s (z ⊞₂ z') (c.convexMeasureDef_74 Λ f) := by
  have hr : Tendsto (fun v => tensorLiouvilleDef_126 (Λ.Q f • z') (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 v))) cofinite
      (𝓝 (Λ.Q f * tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z') (c.convexMeasureDef_74 Λ f))) := by
    simpa only [CoreArithmeticNs3666.convex_measure_eq_lem_1146] using (tendsto_eq_lem_268 c f z').const_mul (Λ.Q f : ℝ)
  have h := CoreArithmeticNs2430.matrix_linear_le_of_tendsto_lem_6 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c (Λ.Q f • z) (Λ.Q f • z') hr
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, ← mul_add] at h
  exact le_of_mul_le_mul_left h (convex_measure_lt_lem_396 f)

theorem convex_measure_le_lem_3824 : ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) ≤ tensorLiouvilleDef_126 z ((c.convexMeasureDef_74 Λ f).convex_measure_eq_lem_120 s) := by
  have h := CoreArithmeticNs2430.convex_measure_le_lem_3826 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c (Λ.Q f • z)
  rw [convex_measure_eq_lem_6368, abs_eq_lem_240, CoreArithmeticNs3666.convex_measure_eq_lem_1146] at h
  exact le_of_mul_le_mul_left h (convex_measure_lt_lem_396 f)

theorem convex_measure_le_lem_2564 : (ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f)) -
    (ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c'.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c'.convexMeasureDef_74 Λ f)) ≤
      dist z z' * dist (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) := by
  have h := CoreArithmeticNs2430.matrix_linear_le_lem_486 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c c' (Λ.Q f • z) (Λ.Q f • z')
  rw [convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_3128] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (convex_measure_lt_lem_396 f)

theorem convex_measure_le_lem_3944 :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f) ≤ dist z z' * norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) := by
  have h := CoreArithmeticNs2430.matrix_linear_le_lem_2242 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c (Λ.Q f • z) (Λ.Q f • z')
  rw [convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_eq_lem_5216] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (convex_measure_lt_lem_396 f)

theorem convex_measure_eq_lem_1896 : IsConvexMeasureLePred68 fun z => ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f) := by
  intro x y t ht
  beta_reduce
  have h := CoreArithmeticNs2430.matrix_linear_eq_lem_7412 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) c (Λ.Q f • x) (Λ.Q f • y) t ht
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5964 _ _ _ ht, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368] at h
  exact le_of_mul_le_mul_left (by linear_combination h) (convex_measure_lt_lem_396 f)

theorem convex_measure_le_lem_2648 : tensorLiouvilleDef_126 (c.convexMeasureDef_74 Λ f) (c'.convexMeasureDef_74 Λ f) - √(dist z z' ^ 2 + norm_integral_eq_of_measurable_lem (c.convexMeasureDef_74 Λ f) ^ 2 -
    2 * (ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c.convexMeasureDef_74 Λ f))) * norm_integral_eq_of_measurable_lem (c'.convexMeasureDef_74 Λ f) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 s z' (c'.convexMeasureDef_74 Λ f) - ConvexMeasureNs1422.convex_measure_le_lem_46 s z (c'.convexMeasureDef_74 Λ f) := by
  have hQ := convex_measure_lt_lem_396 (Λ := Λ) f
  have h := CoreArithmeticNs2430.matrix_linear_le_lem_1874 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem f s)) (convexMeasureDef_590 c _ hQ) c' (Λ.Q f • z) (Λ.Q f • z')
  rw [← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) _ _ f, ← CoreArithmeticNs2430.convex_measure_eq_lem_408 (Λ := Λ) _ _ f,
    convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_6368, convex_measure_eq_lem_1408 c (Λ.core_arithmetic_le_lem_6550 f), CoreArithmeticNs3666.convex_measure_eq_lem_1146,
    CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_zero_lem, convex_measure_lt_lem_58, convex_measure_lt_lem_58, convex_measure_eq_lem_5216 c' f,
    show ∀ q d n a b : ℝ, (q * d) ^ 2 + (q * n) ^ 2 - 2 * (q * (q * a) - q * (q * b)) =
      q ^ 2 * (d ^ 2 + n ^ 2 - 2 * (a - b)) from fun _ _ _ _ _ => by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ.le] at h
  exact le_of_mul_le_mul_left (by linear_combination h) hQ

end ConvexMeasureNs166
end ConvexMeasureNs2026
end PlacedTensorLiouville
