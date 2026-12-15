module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M)

theorem convex_measure_eq_lem_4690 (y : M.F) : ConvexMeasureNs1122 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) :=
  c.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.1 fun a => by rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]; exact c.convex_measure_eq_lem_4312 _

theorem convex_measure_eq_lem_3264 (y : M.F) : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') :=
  c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (c.matrix_linear_eq_lem_3368.convex_measure_iff_lem_44.2 (convex_measure_eq_lem_4690 c y)) c.matrix_linear_eq_lem_3368.convex_measure_eq_lem_1652

theorem core_arithmetic_prop_lem_1526 {y : M.F} {S : ℕ} (hy : ConvexMeasureNs836 y S) : ConvexMeasureNs836 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 Unit
  · rw [hy.2.2]; exact c.matrix_le_lem_14 Unit

variable {n : ℕ} {N L : ℤ}

private theorem convex_measure_prop_lem_894 {U : M.Sub Unit} (hU : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' U) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (abs_le_lem_6 𝔟 g c ⊓ U) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convexMeasureDef_436 g c ⊓ U) := by
  rw [← (swap c).convex_measure_eq_lem_7348 Unit, matrix_linear_eq_of_matrix_lem_126]
  refine ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf ((swap c).mono_eq_lem_50 Unit inf_le_left) ?_)
  exact ((swap c).mono_eq_lem_50 Unit inf_le_right).trans ((swap c).convex_measure_eq_lem_7164 (matrix_linear_iff_lem_330.2 hU)).le

omit hg in
private theorem convex_measure_le_lem_1226 {y y' : M.F} {S S' : ℕ} (hy : ConvexMeasureNs836 y S) (hy' : ConvexMeasureNs836 y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : coreArithmeticDef_804 (matrix_linear_le_lem_32 y) n N ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 y') n N' :=
  matrix_linear_le_lem_1770 fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [matrix_linear_lt_lem_64 hy' h']; exact le_top
    · rw [matrix_linear_eq_lem_12420 hy (by omega)]; exact bot_le

include hg

private theorem convex_measure_eq_lem_5180 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + 1)) = 𝔟.artinGaloisDef_56 := by
  have e : coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1) = coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + 1) := by
    rw [coeffSumDef_2, coeffSumDef_2, inf_assoc, inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 _) n N)]
  rw [← e, ← matrix_linear_eq_lem_958 (det_iff_lem_12 𝔟 _), matrix_linear_eq_lem_8474 𝔟 hg h₀ h₁, matrix_linear_eq_lem_5562 𝔟 hg]

private theorem convex_measure_eq_lem_728 (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n N) - ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g n (N + D)) = D * 𝔟.artinGaloisDef_56 := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [convex_measure_eq_lem_5180 hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem convex_measure_prop_lem_976 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) -
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convexMeasureDef_436 g c ⊓ matrix_linear_le_lem_32 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') (L - N)) := by
  have hY : coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g n L ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (matrix_linear_le_lem_844 (matrix_linear_eq_lem_5722 _) n N), ← inf_assoc, ← matrix_linear_eq_lem_958 hY]
  refine (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf ?_ ?_)).trans (convex_measure_prop_lem_894 𝔟 c (convex_measure_eq_lem_3264 c y _))
  · rw [← matrix_linear_eq_lem_8474 𝔟 hg h₀ h₁]
    exact matrix_linear_iff_lem_1124 (inf_le_inf_right _ inf_le_left)
  · refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_1138 fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨x, hx, rfl⟩ := (matrix_linear_iff_lem_970 hY).1 core_arithmetic_eq_lem_15176
    have hy := matrix_linear_mem_lem_464.1 ((inf_le_left.trans (det_iff_lem_12 𝔟 (matrix_linear_le_lem_32 y))) hx)
    have hz := matrix_linear_mem_lem_464.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := FilteredRingGrading.convex_measure_le_lem_2472 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_818 h ⟨submodule_mem_lem_436 (hy i) (hz i), matrix_linear_ne_lem_130 c _ _⟩

theorem convex_measure_le_lem_764 {y : M.F} {S : ℕ} (hy : ConvexMeasureNs836 y S) :
    𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.convexMeasureDef_436 g c
  set w := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z'
  have hw : ConvexMeasureNs836 w D := ((core_arithmetic_prop_lem_1526 c hy).box c.convex_measure_eq_lem_2568).mono (by omega)
  have convex_measure_eq_lem_6368 : ∀ {x : M.F} {P : ℕ}, ConvexMeasureNs836 x P → P ≤ T →
      𝔟.convex_measure_le_lem_46 g x = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 x) g (2 * T) T) - T * 𝔟.artinGaloisDef_56 := fun hx hP => by
    rw [MatrixLinearNs1896.matrix_linear_eq_lem_8522 hg 𝔟 (hx.mono hP), MatrixLinearNs1896.matrixDef_630, matrix_linear_eq_lem_5870]; rfl
  rw [convex_measure_eq_lem_6368 hy (by omega), convex_measure_eq_lem_6368 c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g (2 * T) T ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) (2 * T) ((T : ℤ) - D + k))
  have linear_recurrence_eq_lem_96 : f 0 = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((det_iff_lem_12 𝔟 (matrix_linear_le_lem_32 y)).trans
      (convex_measure_le_lem_1226 hy c.int (N := T) (N' := T - D) (by omega)))]
  have mvpolyPolyDerivDef_68 : f (2 * D) = ConvexMeasureNs826.matrixLinearDef_900 (coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (2 * T) (T + D)) := by
    simp only [f, coeffSumDef_2]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (convex_measure_le_lem_1226 c.int hy (by omega))]
  have card_le_lem_910 : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := convex_measure_prop_lem_976 hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [matrix_linear_le_lem_32, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum card_le_lem_910
  have h_step_hyp_62628 := hw.sum_mem_lem_1380 φ
  rw [Finset.sum_range_sub', linear_recurrence_eq_lem_96, mvpolyPolyDerivDef_68] at sum
  rw [matrix_eq_of_det_lem_4 hg] at h_step_hyp_62628
  linarith [convex_measure_eq_lem_728 hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem convex_measure_le_lem_1922 (y y' : M.F) : 𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g y' ≤ √𝔟.artinGaloisDef_56 * dist y y' := by
  refine le_of_tendsto ((MatrixLinearNs1896.tendsto_eq_lem_384 hg 𝔟 y).sub (MatrixLinearNs1896.tendsto_eq_lem_384 hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) = √(q * 𝔟.artinGaloisDef_56) := by
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), FilteredRingGrading.integral_eq_lem_300, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 hg]
  have hb : dist (convexMeasureDef_428 y q) (convexMeasureDef_428 y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, matrix_linear_mem_lem_226, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) (convexMeasureDef_428 y q) (convexMeasureDef_428 y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (FilteredRingGrading.propIndicator _) (convexMeasureDef_428 y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem convex_measure_eq_of_mono_lem_24 (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.convex_measure_le_lem_46 g ((x.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos) :=
  fun θ θ' h => MatrixLinearNs1896.matrix_linear_le_lem_8 hg 𝔟 fun a => by
    simp only [FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_zero_lem_412]
    exact x.anti (by linarith)

omit hg in
private theorem convex_measure_eq_lem_756 (x : M.F) (θ : ℝ) :
    c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 ((x.convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos) =
      ((c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x).convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos := by
  ext a
  simp only [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_zero_lem_412]

omit hg in
private theorem convex_measure_prop_lem_1510 (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ConvexMeasureNs836 (((y.convex_measure_le_lem_8 A).convex_measure_eq_lem_126 θ).convex_measure_prop_lem 1 0 one_pos) (A + 1) := by
  have hA := FilteredRingGrading.convex_measure_prop_lem_1338 y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_eq_zero_lem_412]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem convex_measure_eq_lem_388 (y : M.F) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') =
    (MatrixLinearNs1896.const (𝔟.convexMeasureDef_436 g c)).convex_measure_le_lem_46 g (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y) + tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) c.z' := by
  rw [MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg]
  exact ConvexMeasureNs1122.convex_measure_le_lem_3684 c.matrix_linear_eq_lem_3368.symm (convex_measure_eq_lem_4690 c y).symm (convex_measure_eq_zero_lem_156 𝔟 g c).symm

private theorem convex_measure_le_lem_518 (y : M.F) (A : ℕ) :
    𝔟.convex_measure_le_lem_46 g (y.convex_measure_le_lem_8 A) - 𝔟.convex_measure_le_lem_46 g c.z ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (y.convex_measure_le_lem_8 A) ⊞₂ c.z') := by
  have i₁ := (convex_measure_eq_of_mono_lem_24 hg 𝔟 (y.convex_measure_le_lem_8 A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (convex_measure_eq_of_mono_lem_24 hg (MatrixLinearNs1896.const (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (y.convex_measure_le_lem_8 A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) c.z'))) fun θ hθ => by
      rw [← convex_measure_eq_lem_756, ← convex_measure_eq_lem_388 hg 𝔟 c]
      exact convex_measure_le_lem_764 hg 𝔟 c (convex_measure_prop_lem_1510 y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← MatrixLinearNs1896.integral_eq_lem_246 hg,
    ← MatrixLinearNs1896.integral_eq_lem_246 hg] at h
  rw [convex_measure_eq_lem_388 hg 𝔟 c]
  simpa using h

theorem convex_measure_le_lem_3764 (y : M.F) :
    𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convexMeasureDef_436 g c)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') := by
  set φ := 𝔟.convexMeasureDef_436 g c
  set k := √𝔟.artinGaloisDef_56 + norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator φ)
  have bound : ∀ A : ℕ, 𝔟.convex_measure_le_lem_46 g y - 𝔟.convex_measure_le_lem_46 g c.z - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator φ) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ c.z') ≤
      k * dist y (y.convex_measure_le_lem_8 A) := fun A => by
    have h₁ := convex_measure_le_lem_1922 hg 𝔟 y (y.convex_measure_le_lem_8 A)
    have h₂ := convex_measure_le_lem_518 hg 𝔟 c y A
    rw [convex_measure_eq_lem_388 hg 𝔟 c, MatrixLinearNs1896.matrix_linear_eq_lem_1028 hg] at h₂ ⊢
    have h₃ := convex_measure_le_lem_66 (FilteredRingGrading.propIndicator φ) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 (y.convex_measure_le_lem_8 A)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y)
    have h₄ := c.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul (y.convex_measure_le_lem_8 A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.convex_measure_le_lem_8 A)] at h₄
    nlinarith [convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator φ)]
  have lim := (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
