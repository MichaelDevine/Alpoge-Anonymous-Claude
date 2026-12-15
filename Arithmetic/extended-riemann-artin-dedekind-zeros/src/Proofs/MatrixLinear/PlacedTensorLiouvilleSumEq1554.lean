module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem sum_eq_lem_1554 {J : Type} [Fintype J] (x : J → M.F) : (convexMeasureDef_684 x).integrable_integral_eq_of_tendsto_lem = ∑ j, (x j).integrable_integral_eq_of_tendsto_lem := by
  have h1 : (convexMeasureDef_684 fun _ : J => (FilteredRingGrading.const 1 : M.F)) = FilteredRingGrading.const 1 := by
    refine FilteredRingGrading.ext (funext fun a => (ConvexMeasureRingNs.convex_measure_eq_lem_1106 (convex_measure_eq_lem_2670 _) a).trans ?_)
    simp only [FilteredRingGrading.convex_measure_le_lem_3048]
    split_ifs <;> simp [convex_measure_eq_lem_6178, matrix_linear_eq_lem_10586]
  have h2 := sum_eq_lem_264 (fun _ : J => (FilteredRingGrading.const 1 : M.F)) x
  rw [h1, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] at h2
  simp [h2, FilteredRingGrading.convex_measure_eq_lem_1096]

theorem convex_measure_eq_lem_4768 (q : ℕ) : mass_2 (M.Sub (Fin q)) = q * M.mass_2 := by
  have h : mass_2 (M.Sub (Fin q)) = ConvexMeasureNs826.matrixLinearDef_900 (sum_eq_of_has_deriv_lem fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [convex_measure_eq_lem_6178]
    rfl
  rw [h, sum_eq_lem_2432]
  simp [ConvexMeasureNs826.mass_2]

theorem card_eq_lem_162 (z : M.F) (q : ℕ) : (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem = (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem + q * z.integrable_integral_eq_of_tendsto_lem := by
  show (convexMeasureDef_684 _).integrable_integral_eq_of_tendsto_lem = (convexMeasureDef_684 _).integrable_integral_eq_of_tendsto_lem + _
  rw [sum_eq_lem_1554, sum_eq_lem_1554]
  simp [FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_zero_lem_854, Finset.sum_add_distrib]
  ring

theorem convex_measure_eq_lem_6914 (z : M.F) (q : ℕ) (a : ℝ) : (convexMeasureDef_428 z q).step a = sum_eq_of_has_deriv_lem fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (ConvexMeasureRingNs.convex_measure_eq_lem_1106 (convex_measure_eq_lem_2670 _) a).trans ?_
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]

theorem convex_measure_ne_zero_lem_158 (z : M.F) (c : ℝ) (q : ℕ) : convexMeasureDef_428 (z.convex_measure_eq_lem_126 c) q = (convexMeasureDef_428 z q).convex_measure_eq_lem_126 c := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, convex_measure_eq_lem_6914, convex_measure_eq_lem_6914]
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_right_comm]

theorem convex_measure_eq_lem_212 {L : Type*} [CoreArithmeticExtendNs4 L] {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (c : ℝ) :
    t • x.convex_measure_eq_lem_126 c = (t • x).convex_measure_eq_lem_126 (t * c) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem convex_measure_eq_lem_2774 (c : CoreArithmeticNs2430 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).integrable_integral_eq_of_tendsto_lem = q * (c.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.abs_integral_le_lem, FilteredRingGrading.abs_integral_le_lem, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a = (c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q := ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  have h2 : (c.convex_measure_eq_lem_120 p).step a = (c.step a).convex_measure_eq_lem_120 p := ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a
  have h3 : val ((c.step a).mvpoly_poly_ideal_eq_zero_lem_10 g q) = q * val ((c.step a).convex_measure_eq_lem_120 p) := by
    show ConvexMeasureNs826.matrixLinearDef_900 _ = _ * ConvexMeasureNs826.matrixLinearDef_900 _
    rw [MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp]
  have h4 : mass_2 (M.Sub Unit) = M.mass_2 := rfl
  rw [h1, h2, h3, convex_measure_eq_lem_4768, h4]
  split_ifs <;> ring

include hg in
theorem convex_measure_mem_lem_448 (𝔟 : MatrixLinearNs1896 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g m).1 := by
  rw [← MatrixLinearNs1896.convex_measure_le_lem_2844 𝔟 hg m n]
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ?_
  convert hy using 1
  funext i
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, matrixCoeffDef_6, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : Data2 M k) (hk : 2 ≤ k) (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem convex_measure_eq_lem_1692 (q : ℕ) : convexMeasureDef_428 (0 : M.F) q ⊞₂ ξ⁻¹ • D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q = convexMeasureDef_428 (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) q := by
  refine FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) ?_
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    rintro y ⟨hy0, h_step_hyp_6362⟩
    rw [convex_measure_eq_lem_6914] at hy0
    rw [convex_measure_eq_lem_6914, matrix_linear_iff_lem_502]
    have matrix_eq_zero_lem_168 : (ξ⁻¹ • D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step b = (D.matrixLinearDef_38.step (b * ξ)).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
      rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ _
    rw [matrix_eq_zero_lem_168] at h_step_hyp_6362
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (matrix_linear_iff_lem_502 _ y).1 hy0 i
      rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right (by linarith), CoreArithmeticNs170.Sub.matrix_eq_lem_10] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, PolynomialRingsNs244, BinaryPolynomial⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := convex_measure_mem_lem_448 hg (D.matrixLinearDef_38.step (b * ξ)) h_step_hyp_6362 PolynomialRingsNs244
    have hl := (matrix_linear_iff_lem_502 _ _).1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (matrix_linear_eq_of_matrix_det_lem_156 D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [PolynomialRingsNs244 i hi]
      exact Submodule.zero_mem _
    · have core_arithmetic_prop_lem_2620 : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := BinaryPolynomial i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [card_eq_lem_162, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, convex_measure_eq_lem_2774 hg D.matrixLinearDef_38 hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem convex_measure_le_lem_4156 (q : ℕ) (y : FilteredRingGrading (M.Sub (Fin q))) : tensorLiouvilleDef_126 (D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) y / ξ ≤
    tensorLiouvilleDef_126 (convexMeasureDef_428 (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) q) y - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) y := by
  rw [← convex_measure_eq_lem_1692 hg D hk hoff hξ h0 q]
  have h1 := convex_measure_le_lem_3684 y (convexMeasureDef_428 (0 : M.F) q) (ξ⁻¹ • D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  rw [convex_measure_eq_lem_5064] at h1
  rw [convex_measure_eq_lem_500 (D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q), convex_measure_eq_lem_500 _ y, convex_measure_eq_lem_500 _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem convex_measure_le_lem_840 (c : CoreArithmeticNs2430 M) : D.matrixLinearDef_38.convexMeasureDef_492 c / ξ ≤ c.convex_measure_le_lem_46 g (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) := by
  refine ge_of_tendsto (CoreArithmeticNs2430.tendsto_eq_lem_384 hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := convex_measure_le_lem_4156 hg D hk hoff hξ h0 q (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  have h2 := CoreArithmeticNs2430.matrix_linear_le_lem_578 hg D.matrixLinearDef_38 c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem convex_measure_le_lem_3520 (hM : M.mass_2 = 1) (z : M.F) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254 ^ 2 / ξ - dist z.matrix_linear_eq_lem_3254 (ξ⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254) * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254
      + z.integrable_integral_eq_of_tendsto_lem * (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).integrable_integral_eq_of_tendsto_lem ≤ D.matrixLinearDef_38.convex_measure_le_lem_46 g z := by
  have hm : mass_2 (M.Sub Unit) = 1 := hM
  have matrix_linear_le_lem_250 : ∀ (x : M.F) (t : ℝ), D.matrixLinearDef_38.convex_measure_le_lem_46 g (x.convex_measure_eq_lem_126 t) = D.matrixLinearDef_38.convex_measure_le_lem_46 g x + t *
      (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).integrable_integral_eq_of_tendsto_lem :=
    fun x t => by
    refine tendsto_nhds_unique (CoreArithmeticNs2430.tendsto_eq_lem_384 hg D.matrixLinearDef_38 _) ?_
    refine ((CoreArithmeticNs2430.tendsto_eq_lem_384 hg D.matrixLinearDef_38 x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [convex_measure_ne_zero_lem_158, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_2774 hg D.matrixLinearDef_38 hoff.1 q]
    field_simp
    ring
  have hct := convex_measure_le_lem_840 hg D hk hoff hξ h0 D.matrixLinearDef_38
  rw [CoreArithmeticNs2430.matrix_linear_le_lem_1108 D.matrixLinearDef_38 hoff.1] at hct
  set h := D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)
  have hw : (ξ⁻¹ • h).matrix_linear_eq_lem_3254 = ξ⁻¹ • h.matrix_linear_eq_lem_3254 := by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_lem_212 (inv_ne_zero h0), FilteredRingGrading.integral_le_lem_12]
    congr 1
    ring
  have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem h ^ 2 = norm_integral_eq_of_measurable_lem h.matrix_linear_eq_lem_3254 ^ 2 + h.integrable_integral_eq_of_tendsto_lem ^ 2 := by rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm]; ring
  have infPlaceFinPlaceDiscrDef : 0 ≤ norm_integral_eq_of_measurable_lem h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).convex_measure_eq_lem_126 s) z ^ 2 =
      dist z.matrix_linear_eq_lem_3254 (ξ⁻¹ • h.matrix_linear_eq_lem_3254) ^ 2 + ((ξ : ℝ)⁻¹ * h.integrable_integral_eq_of_tendsto_lem + s - z.integrable_integral_eq_of_tendsto_lem) ^ 2 := fun s => by
    rw [FilteredRingGrading.convex_measure_le_lem_2794 hm, FilteredRingGrading.convex_measure_eq_lem_6644 hm, hw, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.integral_le_lem_12, hm,
        dist_comm]
    push_cast
    ring
  set A := norm_integral_eq_of_measurable_lem h.matrix_linear_eq_lem_3254
  set m := h.integrable_integral_eq_of_tendsto_lem
  set μ := z.integrable_integral_eq_of_tendsto_lem
  set d := dist z.matrix_linear_eq_lem_3254 (ξ⁻¹ • h.matrix_linear_eq_lem_3254)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have h_lt_hyp_1990 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := CoreArithmeticNs2430.matrix_linear_le_lem_2242 hg D.matrixLinearDef_38 ((ξ⁻¹ • h).convex_measure_eq_lem_126 s) z
  rw [CoreArithmeticNs2430.matrix_linear_le_lem_1108 D.matrixLinearDef_38 hoff.1, Real.sqrt_sq infPlaceFinPlaceDiscrDef, matrix_linear_le_lem_250] at hlip
  have hD : dist ((ξ⁻¹ • h).convex_measure_eq_lem_126 s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have h_poly_hyp_94 : norm_integral_eq_of_measurable_lem h ≤ S := (sq_le_sq₀ infPlaceFinPlaceDiscrDef hS0).1 (by rw [hS, h_eq_hyp_2362]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).convex_measure_eq_lem_126 s) z * norm_integral_eq_of_measurable_lem h ≤ d * S / (A + ε) * S := mul_le_mul hD h_poly_hyp_94 infPlaceFinPlaceDiscrDef
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have matrix_linear_eq_lem_9940 : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have matrix_linear_eq_lem_662 : norm_integral_eq_of_measurable_lem h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [h_eq_hyp_2362]; ring
  linarith

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
