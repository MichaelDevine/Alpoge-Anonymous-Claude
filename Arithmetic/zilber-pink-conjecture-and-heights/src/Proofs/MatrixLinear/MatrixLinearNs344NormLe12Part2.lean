module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.MatrixLinear.MatrixLinearNs344LinearRecurrencePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem norm_le_lem_12 {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra! h
  set F : (Σ _ : ℕ, ℕ) → ℝ := fun q => c q.2 (q.1 + 1 - q.2)
  set f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨s₀ + p.1 + p.2, s₀ + p.1⟩
  have hinj : Set.InjOn f ↑(Finset.range W ×ˢ Finset.range W) := by
    rintro ⟨a, u⟩ - ⟨a', u'⟩ - hq
    simp only [f, Sigma.mk.injEq, heq_eq_eq] at hq
    exact Prod.ext (by omega) (by omega)
  have key : ∑ p ∈ Finset.range W ×ˢ Finset.range W, c (s₀ + p.1) (p.2 + 1) ≤ S := by
    calc _ = ∑ p ∈ Finset.range W ×ˢ Finset.range W, F (f p) :=
          Finset.sum_congr rfl fun p _ => by
            simp only [F, f]
            congr 1
            omega
      _ = ∑ q ∈ (Finset.range W ×ˢ Finset.range W).image f, F q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ (Finset.range T).sigma fun t => Finset.range (t + 1), F q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => hc _ _
          intro q hq
          simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, f] at hq
          obtain ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ := hq
          simp only [Finset.mem_sigma, Finset.mem_range]
          omega
      _ ≤ S := by rw [Finset.sum_sigma]; exact hS
  have coeff_ne_zero_of_val_lem : (Finset.range W ×ˢ Finset.range W).Nonempty := ⟨(0, 0), by simp [hW]⟩
  have lt := Finset.sum_lt_sum_of_nonempty coeff_ne_zero_of_val_lem (f := fun _ => S)
    (g := fun p => (W : ℝ) ^ 2 * c (s₀ + p.1) (p.2 + 1)) fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact h _ hp.1 _ hp.2
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul] at lt
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (W : ℝ) ^ 2)
  push_cast at lt
  nlinarith

structure MatrixLinearNs1560 (M : ConvexMeasureNs826.{0} K) where
  x₀ : M.F
  x' : M.F
  x₁ : M.F
  R : ℕ
  val_fld_3274 : ConvexMeasureNs836 x₀ R
  convex_measure_eq_lem_2568 : ConvexMeasureNs836 x' R
  val_fld_1504 : ConvexMeasureNs836 x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace MatrixLinearNs1560
variable (T : MatrixLinearNs1560 M)

def convexMeasureDef_14 (K : Type) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

theorem matrix_det_ne_zero_lem_48 (v : Fin 3) : (convexMeasureDef_14 K v).det ≠ 0 := by
  fin_cases v <;> simp [convexMeasureDef_14, Matrix.det_fin_two]

theorem matrix_linear_ne_lem_32 : Pairwise fun v w => convexMeasureDef_14 K v 0 0 * convexMeasureDef_14 K w 0 1 ≠ convexMeasureDef_14 K v 0 1 * convexMeasureDef_14 K w 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [convexMeasureDef_14] at hvw ⊢

theorem matrix_linear_eq_lem_10122 (v : Fin 3) : ConvexMeasureNs836 (![T.x₀, T.x', T.x₁] v) T.R := by
  fin_cases v
  exacts [T.val_fld_3274, T.convex_measure_eq_lem_2568, T.val_fld_1504]

def matrixLinearDef_14 : Data2 M 3 := ⟨convexMeasureDef_14 K, matrix_det_ne_zero_lem_48, matrix_linear_ne_lem_32, ![T.x₀, T.x', T.x₁], fun _ => T.R, T.matrix_linear_eq_lem_10122⟩
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem mono_eq_lem_126 : Monotone T.A := fun _ _ h => T.x₀.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem mono_eq_lem_22 : Monotone T.A' := fun _ _ h => T.x'.anti (sub_le_sub_left (Nat.cast_le.2 h) _)
theorem matrix_linear_le_lem_2180 : T.matrixLinearDef_14.PolynomialRingsNs1248 = 3 * T.R := by
  simp [Data2.PolynomialRingsNs1248, matrixLinearDef_14]

theorem matrix_linear_eq_lem_13550 {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := T.compl ((T.R : ℤ) - i)
  push_cast at h
  have hx : (((e - 1 - i : ℕ) : ℝ)) + i + 1 ≤ 2 * T.R := by
    exact_mod_cast (by omega : e - 1 - i + i + 1 ≤ 2 * T.R)
  refine eq_bot_iff.2 (le_trans (inf_le_inf_left _ (T.x'.anti ?_)) h.inf_eq_bot.le)
  linarith

theorem matrix_linear_eq_zero_lem_998 : T.x₀.integrable_integral_eq_of_tendsto_lem + T.x'.integrable_integral_eq_of_tendsto_lem = 0 := by
  have h : T.x₀.ConvexMeasureShiftNs T.x' := FilteredRingGrading.convex_measure_prop_lem_1336 dense_irrational fun a ha => by
    have hf : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha.ne_int ⌊a⌋).symm
    have hc : ⌈a⌉ = ⌊a⌋ + 1 :=
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith [Int.lt_floor_add_one a]⟩
    have := T.compl ⌈a⌉
    rw [T.val_fld_3274.1 a, T.convex_measure_eq_lem_2568.1 (-a), Int.ceil_neg]
    rw [hc] at this ⊢
    convert this using 3
    push_cast; ring
  rw [h.integrable_integral_eq_of_tendsto_lem]
  ring

theorem matrix_linear_eq_lem_6196 (e : ℕ) (y : Fin e → M.W) (i : Fin e) : arithmeticAction M.W (matrixDef_736 (convexMeasureDef_14 K 1) e) y i = y i.rev := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single i.rev]
  · have : e - 1 - (e - (i + 1)) = (i : ℕ) := by omega
    simp [matrixDef_736, convexMeasureDef_14, matrixMatrixDef_274, coeff_X_pow, Fin.val_rev, this]
  · intro j _ hj
    have : (i : ℕ) ≠ e - 1 - j := fun h' => hj (Fin.ext (by rw [Fin.val_rev]; omega))
    simp [matrixDef_736, convexMeasureDef_14, matrixMatrixDef_274, coeff_X_pow, this]
  · simp

theorem matrix_linear_eq_lem_7482 (e : ℕ) : sumDef_528 K e * matrixDef_736 (convexMeasureDef_14 K 2) e = 1 := by
  ext j k
  have hp : ((X - C (1 : K)) ^ (k : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    exact k.2
  have key : ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) * ((X - C (1 : K)) ^ (k : ℕ)).coeff i =
      (taylor 1 ((X - C (1 : K)) ^ (k : ℕ))).coeff j := by
    rw [taylor_coeff, hasseDeriv_apply, sum_over_range' _ (fun n => by simp) e hp, eval_finsetSum,
      ← Fin.sum_univ_eq_sum_range]
    simp
  rw [Matrix.mul_apply, Matrix.one_apply]
  convert key using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [sumDef_528, matrixDef_736, convexMeasureDef_14, matrixMatrixDef_274, sub_eq_add_neg]
  · simp [taylor_apply, sub_comp, coeff_X_pow, Fin.val_inj]

theorem matrix_linear_exists_lem_886 (e : ℕ) : T.matrixLinearDef_14.polynomialRingsDef_1168 e ≤ CoreArithmeticStepNs2 T.A T.A' T.P e T.R := by
  have core_arithmetic_eq_lem_15176 : ∀ v, T.matrixLinearDef_14.polynomialRingsDef_1168 e ≤ (sum_eq_of_has_deriv_lem fun j : Fin e => (![T.x₀, T.x', T.x₁] v).step (T.R - (j : ℕ))).map
      (matrixDef_736 (convexMeasureDef_14 K v) e) := fun v => iInf_le _ v
  have h0 : matrixDef_736 (convexMeasureDef_14 K 0) e = 1 := by
    ext i j
    simp [matrixDef_736, convexMeasureDef_14, matrixMatrixDef_274, Matrix.one_apply, coeff_X_pow, Fin.val_inj]
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro f hf
  obtain ⟨y₀, h₀, e₀⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (core_arithmetic_eq_lem_15176 0) hf)
  obtain ⟨y₁, h₁, e₁⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (core_arithmetic_eq_lem_15176 1) hf)
  obtain ⟨y₂, h₂, e₂⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (core_arithmetic_eq_lem_15176 2) hf)
  rw [h0, core_arithmetic_eq_lem_248] at e₀
  subst e₀
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.2 ⟨(matrix_linear_iff_lem_502 _ _).2 fun i => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.2 ⟨(matrix_linear_iff_lem_502 _ _).1 h₀ i, ?_⟩,
    CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.2 ?_⟩
  · have h := (matrix_linear_iff_lem_502 _ _).1 h₁ i.rev
    have hr : ((i.rev : ℕ)) = e - 1 - i := by rw [Fin.val_rev]; omega
    rw [hr] at h
    rw [← e₁, matrix_linear_eq_lem_6196]
    exact h
  · rw [← e₂, ← core_arithmetic_eq_lem_24950, matrix_linear_eq_lem_7482, core_arithmetic_eq_lem_248]
    refine (matrix_linear_iff_lem_502 _ _).2 fun j => ?_
    have h := (matrix_linear_iff_lem_502 _ _).1 h₂ j
    show _ ∈ (T.x₁.step (((T.R : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℝ)).1
    push_cast
    exact h

def suppSumDef (s d : ℕ) : ℝ := matrixLinearDef_900 (T.P (T.R - s)) - matrixLinearDef_900 (Val T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem matrix_linear_le_lem_1636 (s d : ℕ) : 0 ≤ T.suppSumDef s d := sub_nonneg.2 (core_arithmetic_le_lem_1328 (matrix_linear_le_lem_1492 _ _))

def CoreArithmeticNs2824 (e : ℕ) : ℝ := ∑ j ∈ Finset.range e, matrixLinearDef_900 (T.x₁.step ((3 * T.R : ℕ) - j)) - matrixLinearDef_900 (T.matrixLinearDef_14.polynomialRingsDef_1168 e)

theorem matrix_linear_le_lem_800 {e : ℕ} (he : e ≤ 2 * T.R) : 0 ≤ T.CoreArithmeticNs2824 e := by
  have h0 : T.matrixLinearDef_14.polynomialRingsDef_1168 e = ⊥ :=
    eq_bot_iff.2 ((T.matrix_linear_exists_lem_886 e).trans (matrix_linear_mem_lem_1422 (fun i hi => T.matrix_linear_eq_lem_13550 he hi) _).le)
  rw [CoreArithmeticNs2824, h0, convex_measure_eq_zero_lem_754, sub_zero]
  exact Finset.sum_nonneg fun _ _ => matrix_le_lem_220 _

theorem sum_le_lem_712 (t : ℕ) : ∑ s ∈ Finset.range t, T.suppSumDef s (t - s) ≤ T.CoreArithmeticNs2824 (2 * T.R + t) := by
  have hS := sum_le_lem_1098 T.mono_eq_lem_126 T.mono_eq_lem_22 (P := T.P) (e := 2 * T.R)
    (fun i hi => T.matrix_linear_eq_lem_13550 le_rfl hi) t (T.R : ℤ)
  have hG := core_arithmetic_le_lem_1328 (T.matrix_linear_exists_lem_886 (2 * T.R + t))
  have hP : ∑ s ∈ Finset.range t, matrixLinearDef_900 (T.P (T.R - s)) ≤
      ∑ j ∈ Finset.range (2 * T.R + t), matrixLinearDef_900 (T.x₁.step ((3 * T.R : ℕ) - j)) := by
    rw [Finset.sum_range_add]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => matrix_le_lem_220 _)
      (Finset.sum_le_sum fun s _ => le_of_eq ?_)
    simp only [P]
    congr 2
    push_cast
    ring
  simp only [suppSumDef, CoreArithmeticNs2824, Finset.sum_sub_distrib]
  linarith

variable [Infinite K]

theorem sum_mem_lem_1782 {z : M.F} {ρ : ℕ} (hz : ConvexMeasureNs836 z ρ) :
    ∑ e ∈ Finset.range (2 * ρ), ∑ j ∈ Finset.range (e + 1), matrixLinearDef_900 (z.step (ρ - j)) =
      (norm_integral_eq_of_measurable_lem z ^ 2 + (2 * ρ + 1) * z.integrable_integral_eq_of_tendsto_lem + ρ * (ρ + 1) * M.mass_2) / 2 := by
  let D : Data2 M 1 := ⟨fun _ => 1, fun _ => by simp, fun v w h => (h (Subsingleton.elim v w)).elim,
    fun _ => z, fun _ => ρ, fun _ => hz⟩
  have hq : ((1 : K), (0 : K)) ≠ 0 := by simp
  have hR : D.PolynomialRingsNs1248 = ρ := by simp [Data2.PolynomialRingsNs1248, D]
  have h2 : ∀ e, matrixLinearDef_900 (D.polynomialRingsDef_1168 e) = ∑ j ∈ Finset.range e, matrixLinearDef_900 (z.step (ρ - j)) := fun e => by
    rw [D.sum_mem_lem_2044 hq, convex_measure_eq_lem_6014 D _ hq, hR]
  calc _ = ∑ e ∈ Finset.range (2 * D.PolynomialRingsNs1248), matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 1)) := by
        rw [hR]
        exact Finset.sum_congr rfl fun e _ => (h2 (e + 1)).symm
    _ = _ := by
      rw [D.sum_mem_lem_1246 hq, convex_measure_eq_lem_6014 D _ hq, hR]
      simp [D]

theorem sum_mem_lem_86 {q : K × K} (hq : q ≠ 0) :
    ∑ e ∈ Finset.range (2 * (3 * T.R)), T.CoreArithmeticNs2824 (e + 1) = (norm_integral_eq_of_measurable_lem T.x₁ ^ 2 - norm_integral_eq_of_measurable_lem (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 q) ^ 2) / 2 := by
  have h1 := sum_mem_lem_1782 (T.val_fld_1504.mono (by omega : T.R ≤ 3 * T.R))
  have h2 := T.matrixLinearDef_14.sum_mem_lem_1246 hq
  rw [T.matrix_linear_le_lem_2180] at h2
  have hm : ∑ v, (T.matrixLinearDef_14.z v).integrable_integral_eq_of_tendsto_lem = T.x₁.integrable_integral_eq_of_tendsto_lem := by
    rw [Fin.sum_univ_three]
    show T.x₀.integrable_integral_eq_of_tendsto_lem + T.x'.integrable_integral_eq_of_tendsto_lem + T.x₁.integrable_integral_eq_of_tendsto_lem = _
    linarith [T.matrix_linear_eq_zero_lem_998]
  simp only [CoreArithmeticNs2824, Finset.sum_sub_distrib]
  rw [h1, h2, hm]
  push_cast
  ring

theorem matrix_linear_exists_lem_944 {q : K × K} (hq : q ≠ 0) {s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.suppSumDef (s₀ + a) (u + 1) ≤ (norm_integral_eq_of_measurable_lem T.x₁ ^ 2 - norm_integral_eq_of_measurable_lem (T.matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 q) ^ 2) / 2 := by
  refine norm_le_lem_12 T.matrix_linear_le_lem_1636 hW hT ?_
  rw [← T.sum_mem_lem_86 hq, show 2 * (3 * T.R) = 2 * T.R + 4 * T.R by ring, Finset.sum_range_add]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun e he => T.matrix_linear_le_lem_800 (by
      simp only [Finset.mem_range] at he
      omega))
    (Finset.sum_le_sum fun t _ => ?_)
  exact (T.sum_le_lem_712 (t + 1)).trans_eq (by rw [add_assoc])

end MatrixLinearNs1560
end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
