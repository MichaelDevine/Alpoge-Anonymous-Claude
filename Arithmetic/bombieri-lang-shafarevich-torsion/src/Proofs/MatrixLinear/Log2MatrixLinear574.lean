import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs980NormLe182
import Proofs.PolynomialRings.PolynomialRingsNs1242MvpolyPolyEq

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.Log2

open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs186.MatrixLinearNs980 Arithmetic2.Hyperbolic.Log2.ConvexMeasureNs1032.PolynomialRingsNs186.PolynomialRingsNs1242

variable {N n : ℕ}

private def matrixLinearDef_574 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (y : Space2 N) (c : Fin n → Space2 C.R) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)), ∑ j, matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j)),
    matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) / matrixNormSumDef y ^ ((n + 1) * (C.k + 1)), φ y)

private lemma matrix_linear_eq_lem_11580 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (c : Fin n → Space2 C.R)
    {a : ℂ} (ha : a ≠ 0) :
    matrixLinearDef_574 C δ φ (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = matrixLinearDef_574 C δ φ y c := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have sumDef_264 := fun V => ((hb y hy).2 V).2.2 a 0 ha
  have h_step_hyp_43902 := fun W : Space2 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 a 0 ha
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hny := tensor_liouville_lt_lem_26 hy.1
  simp only [matrixLinearDef_574, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 a y ha⟩
  · rw [polynomial_rings_eq_lem_4638 C.toPair ha]; simpa using sumDef_264 (schemes_curves_prop_lem_8 C.field y (c j))
  · rw [polynomial_rings_eq_lem_4638 C.toPair ha]; simpa using h_step_hyp_43902 (schemes_curves_prop_lem_8 C.field y (c j))
  · rw [polynomial_rings_eq_lem_5208 C.toPair ha, norm_eq_lem_30 hG, norm_le_lem_182, mul_pow, ← pow_mul, norm_pow, ← pow_mul]
    field_simp
    ring_nf

private lemma cont_eq_lem_328 (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) (c : Fin n → Space2 C.R) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ContinuousWithinAt (fun z => matrixLinearDef_574 C δ φ z c) C.matrix_linear_nonempty_lem_12 y := by
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy0 : y ≠ 0 := hy.1
  simp only [matrixLinearDef_574]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have core_arithmetic_prop_lem_2620 : ContinuousWithinAt (fun z => (H z, z)) C.matrix_linear_nonempty_lem_12 y := (h_ne_zero_hyp_124 y hy).prodMk continuousWithinAt_id
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × Space2 N =>
        ∑ j, convexMeasureDef_116 (Matrix.of m.1) (schemes_curves_prop_lem_8 C.field m.2 (c j)) :=
      continuous_finsetSum _ fun j _ =>
        matrix_eq_of_cont_lem.comp (continuous_fst.prodMk ((polynomial_rings_eq_of_mvpoly_poly_lem_758 _ _).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt core_arithmetic_prop_lem_2620).congr (fun z hz => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH z hz).2 _
    · exact Finset.sum_congr rfl fun j _ => (hH y hy).2 _
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt ((fun q : Space2 N × Space2 N => matrixNormDef q.1 q.2) ∘
        fun z => (z, schemes_curves_prop_lem_8 C.field z (c j))) y :=
      ContinuousAt.comp (cont_eq_lem_358 (V := schemes_curves_prop_lem_8 C.field y (c j)) hy0)
        (continuous_id.prodMk (polynomial_rings_eq_of_mvpoly_poly_lem_758 _ _)).continuousAt
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    exact ((cont_matrix_det_ne_zero_lem.comp (polynomial_rings_eq_of_cont_lem_6 C.toPair c)).continuousAt).div
      (cont_eq_lem_56.pow _).continuousAt (pow_ne_zero _ (tensor_liouville_lt_lem_26 hy0).ne')
  · exact (hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt

private lemma matrix_linear_eventually_lem_156 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y₀ : Space2 N} {c₀ : Fin n → Space2 C.R} (h₀ : C.LinearRecurrenceNs4 y₀ c₀)
    {O : Set (ℝ × ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (matrixLinearDef_574 C δ φ y₀ c₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.matrix_linear_nonempty_lem_12 → ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O := by
  have hy₀ : y₀ ∈ C.matrix_linear_nonempty_lem_12 := h₀.1
  have hpos : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y₀ c₀) := ((hG C.P (n + 1)).1 _).2.1.mpr h₀.2
  have h1 : ∀ᶠ z in 𝓝 y₀, 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef z c₀) :=
    ((cont_matrix_det_ne_zero_lem.comp (polynomial_rings_eq_of_cont_lem_6 C.toPair c₀)).tendsto y₀).eventually_const_lt hpos
  have h2 : ∀ᶠ z in 𝓝[C.matrix_linear_nonempty_lem_12] y₀, matrixLinearDef_574 C δ φ z c₀ ∈ O :=
    (cont_eq_lem_328 hF hφ c₀ hy₀).tendsto.eventually_mem hO
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, h2] with z matrix_linear_eq_lem_13028 hz2 hzC
  exact ⟨c₀, ⟨hzC, ((hG C.P (n + 1)).1 _).2.1.mp matrix_linear_eq_lem_13028⟩, hz2 hzC⟩

private lemma matrix_linear_eq_of_sum_lem_24 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} {c : Fin n → Space2 C.R} (hc : C.LinearRecurrenceNs4 y c) (j : Fin n)
    (b : Space2 C.R) (g : Fin (n + 1) → ℂ) (hb : schemes_curves_prop_lem_8 C.value y b = ∑ i, g i • C.mvpolyPolyCoeffDef y c i)
    (hg : g j.succ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    C.LinearRecurrenceNs4 y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b)) ∧
      matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b))) =
        t ^ 2 * (‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)) ∧
      ∑ i, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) i)) =
        t ^ 2 * C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y b) +
          s ^ 2 * ∑ i ∈ Finset.univ \ {j}, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c i)) := by
  set k : Fin (n + 1) := j.succ with h_step_hyp_5224
  set c' : Fin n → Space2 C.R := Function.update (fun i => (s : ℂ) • c i) j ((t : ℂ) • b) with hc'
  set d : Fin (n + 1) → ℂ := Fin.cons 1 (Function.update (fun _ => (s : ℂ)) j 1) with hd
  set M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).updateRow k
    ((t : ℂ) • g) with hM₁
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.diagonal d * M₁ with hM
  have h_le_hyp_12580 : M₁.det = (t : ℂ) * g k := by
    have h := Matrix.det_updateRow_sum (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) k ((t : ℂ) • g)
    have artin_galois_le_lem_3434 : (∑ m, ((t : ℂ) • g) m • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) m) = (t : ℂ) • g := by
      funext b'
      simp [Matrix.one_apply, Finset.sum_apply]
    rw [artin_galois_le_lem_3434, Matrix.det_one] at h
    simpa [hM₁] using h
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ a, d a = (s : ℂ) ^ (n - 1) := by
    rw [hd, Fin.prod_univ_succ, Fin.cons_zero, one_mul]
    simp only [Fin.cons_succ]
    rw [Finset.prod_update_of_mem (Finset.mem_univ j), Finset.prod_const, one_mul,
      Finset.card_univ_sdiff, Finset.card_singleton, Fintype.card_fin]
  have diff_det_eq_of_matrix_lem_6 : M.det = (t : ℂ) * g k * (s : ℂ) ^ (n - 1) := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, mvpoly_poly_tot_deg_le_lem_206, h_le_hyp_12580]; ring
  have h_matrix_det_eq_zero_hyp : M.det ≠ 0 := by
    rw [diff_det_eq_of_matrix_lem_6]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ht.ne') hg) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  have sumDef_588 : (fun a => ∑ b', M a b' • C.mvpolyPolyCoeffDef y c b') = C.mvpolyPolyCoeffDef y c' := by
    funext a
    simp only [hM, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · have h0 : (0 : Fin (n + 1)) ≠ k := (Fin.succ_ne_zero j).symm
      simp only [hM₁, Matrix.updateRow_ne h0, hd, Fin.cons_zero, one_mul, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp [Pair.mvpolyPolyCoeffDef]
    · by_cases hi : i = j
      · subst hi
        simp only [hM₁, h_step_hyp_5224, Matrix.updateRow_self, hd, Fin.cons_succ, Function.update_self, one_mul,
          Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [← Finset.smul_sum, ← hb]
        simp [Pair.mvpolyPolyCoeffDef, hc']
        rw [← Complex.coe_smul, ← Complex.coe_smul, polynomial_rings_eq_of_mvpoly_poly_lem_1078]
      · have coeff_ne_zero_of_val_lem : i.succ ≠ k := fun h => hi (Fin.succ_injective _ h)
        simp only [hM₁, Matrix.updateRow_ne coeff_ne_zero_of_val_lem, hd, Fin.cons_succ, Function.update_of_ne hi, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp [Pair.mvpolyPolyCoeffDef, hc', Function.update_of_ne hi]
        rw [← Complex.coe_smul, ← Complex.coe_smul, polynomial_rings_eq_of_mvpoly_poly_lem_1078]
  obtain ⟨hli, h_step_hyp_9926⟩ := lin_indep_det_eq_of_matrix_lem hG hc.2 M h_matrix_det_eq_zero_hyp
  rw [sumDef_588] at hli h_step_hyp_9926
  refine ⟨⟨hc.1, hli⟩, ?_, ?_⟩
  · rw [h_step_hyp_9926, diff_det_eq_of_matrix_lem_6]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
    ring
  · have h_det_eq_hyp_6 : (fun i => C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c' i))) = Function.update
        (fun i => C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y ((s : ℂ) • c i))) j
          (C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y ((t : ℂ) • b))) := by
      funext i
      exact Function.apply_update (fun _ v => C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y v)) _ j _ i
    rw [show ∑ i, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c' i)) =
        ∑ i, (fun i => C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c' i))) i from rfl, h_det_eq_hyp_6,
      Finset.sum_update_of_mem (Finset.mem_univ j), Finset.mul_sum]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1078, norm_eq_lem_112 hF hφ hc.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos ht]

private lemma matrix_linear_prop_lem_2572 (hG : CoreArithmeticStruct482) (hP : IsSumIffPred8) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) (hn : 0 < n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12)
    (hyi : y ∉ C.tot_deg_ne_zero_lem_2) : C.IsExpSumExistsPred δ φ y := by
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨htan, -, -, ⟨ce, hce, h_step_hyp_17426⟩, -⟩ := C.fibre y hy
  set B : Fin (n + 1) → Space2 N := Fin.cons y fun j => schemes_curves_prop_lem_8 C.field y (c j) with hB
  set e : Fin (n + 1) → Space2 C.R := Fin.cons ce c with he
  have heB : ∀ i, schemes_curves_prop_lem_8 C.field y (e i) = B i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, hB] using hce
    · simp [he, hB]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ i, schemes_curves_prop_lem_8 C.value y (e i) = C.mvpolyPolyCoeffDef y c i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [he, Pair.mvpolyPolyCoeffDef] using h_step_hyp_17426
    · simp [he, Pair.mvpolyPolyCoeffDef]
  have h_lin_indep_not_hyp_2 : ¬ LinearIndependent ℂ B := by
    intro h
    refine hyi (((hcb c hc).2).mpr ⟨hy, fun i => ?_, h⟩)
    have h' := htan (e i)
    rw [heB] at h'
    exact h'
  obtain ⟨g, h_step_hyp_2834, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp h_lin_indep_not_hyp_2
  obtain ⟨j, hj⟩ : ∃ j : Fin n, g j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hsum := h_step_hyp_2834
    rw [Fin.sum_univ_succ] at hsum
    simp only [h, zero_smul, Finset.sum_const_zero, add_zero, hB, Fin.cons_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hy.1
    exact hi₀ (Fin.cases hg0 (fun i => h i) i₀)
  set b : Space2 C.R := ∑ i, g i • e i with h_step_hyp_54758
  have h_step_hyp_51306 : schemes_curves_prop_lem_8 C.field y b = 0 := by
    rw [h_step_hyp_54758, sum_mem_of_mvpoly_poly_lem_32]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1078, heB]
    exact h_step_hyp_2834
  have h_step_hyp_39966 : schemes_curves_prop_lem_8 C.value y b = ∑ i, g i • C.mvpolyPolyCoeffDef y c i := by
    rw [h_step_hyp_54758, sum_mem_of_mvpoly_poly_lem_32]
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_1078, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have h0 : C.sum_eq_lem_32 δ φ y 0 = 0 := by simpa using polynomial_rings_eq_zero_lem_294 hF hφ hy 0
  set K := ∑ i ∈ Finset.univ \ {j}, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c i))
  set E := Real.exp (-φ y) * matrixNormSumDef y ^ ((n + 1) * (C.k + 1))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := Real.sqrt (n / (|K| + 1))
  have hK1 : 0 < |K| + 1 := by have := abs_nonneg K; linarith
  have det_eq_lem_132 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (div_pos hnR hK1).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hnR hK1)
  have h_step_hyp_9926 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set X := ‖g j.succ‖ ^ 2 * (s ^ 2) ^ (n - 1) * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)
  have hX : 0 < X := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr hj
    exact mul_pos (mul_pos (pow_pos this 2) (pow_pos (pow_pos hs 2) _)) h_step_hyp_9926
  set t : ℝ := Real.sqrt ((|E| + 1) / X)
  have val_fld_2826 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  have polynomial_rings_eq_lem_2624 : t ^ 2 = (|E| + 1) / X := Real.sq_sqrt (div_pos val_fld_2826 hX).le
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos val_fld_2826 hX)
  obtain ⟨hbasis, h_lt_hyp_2118, sumDef_264⟩ := matrix_linear_eq_of_sum_lem_24 hG hF hφ hc j b g h_step_hyp_39966 hj hs ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [sumDef_264, h_step_hyp_51306, h0, mul_zero, zero_add, det_eq_lem_132]
    have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
      mul_le_mul_of_nonneg_left (le_abs_self K) (div_pos hnR hK1).le
    have h2 : n / (|K| + 1) * |K| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
      nlinarith [abs_nonneg K]
    linarith
  · rw [h_lt_hyp_2118, polynomial_rings_eq_lem_2624, div_mul_cancel₀ _ hX.ne']
    linarith [le_abs_self E]

private lemma matrix_linear_prop_lem_2110 (hG : CoreArithmeticStruct482) (hP : IsSumIffPred8) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) (hn : 0 < n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12)
    {V : Space2 N} (hV : C.ConvexMeasureConeNs6 y V) (hneg : C.sum_eq_lem_32 δ φ y V < 0) : C.IsExpSumExistsPred δ φ y := by
  by_cases hyi : y ∈ C.tot_deg_ne_zero_lem_2
  swap
  · exact matrix_linear_prop_lem_2572 hG hP hF hφ hn hy hyi
  obtain ⟨⟨c, hc⟩, hcb, -, -⟩ := hP N n C.toPair y hy
  obtain ⟨-, -, -, -, h_mem_hyp_2074⟩ := C.fibre y hy
  obtain ⟨b, h_step_hyp_40382⟩ := h_mem_hyp_2074.mpr hyi.2 V hV
  obtain ⟨a₀, a, h_step_hyp_47270, h_step_hyp_51306⟩ := (hcb c hc).1 b
  set g : Fin (n + 1) → ℂ := Fin.cons a₀ a with h_step_hyp_50890
  have h_step_hyp_39966 : schemes_curves_prop_lem_8 C.value y b = ∑ i, g i • C.mvpolyPolyCoeffDef y c i := by
    rw [h_step_hyp_47270, Fin.sum_univ_succ]
    simp [h_step_hyp_50890, Pair.mvpolyPolyCoeffDef]
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h_step_hyp_29564 : V = a₀ • y := by
      rw [← h_step_hyp_40382, h_step_hyp_51306]
      simp [h]
    rw [h_step_hyp_29564, polynomial_rings_eq_zero_lem_294 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  have h_ne_zero_hyp_298 : g j.succ ≠ 0 := by simpa [h_step_hyp_50890] using hj
  set f := C.sum_eq_lem_32 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c i))
  set E := Real.exp (-φ y) * matrixNormSumDef y ^ ((n + 1) * (C.k + 1))
  have h_step_hyp_9926 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := ((hG C.P (n + 1)).1 _).2.1.mpr hc.2
  set P := ‖g j.succ‖ ^ 2 * ((1 : ℝ) ^ 2) ^ (n - 1) * matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c)
  have hP0 : 0 < P := by
    have : 0 < ‖g j.succ‖ := norm_pos_iff.mpr h_ne_zero_hyp_298
    simp only [P, one_pow, mul_one]
    exact mul_pos (pow_pos this 2) h_step_hyp_9926
  have hK0 : 0 ≤ |K| + n + 1 := by have := abs_nonneg K; positivity
  have val_fld_2826 : 0 < |E| + 1 := by have := abs_nonneg E; linarith
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_ne_zero_hyp_1368 : 0 ≤ A := div_nonneg hK0 (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_lt_hyp_742 : 0 < Q := div_pos val_fld_2826 hP0
  set t : ℝ := Real.sqrt (A + Q)
  have polynomial_rings_eq_lem_2624 : t ^ 2 = A + Q := Real.sq_sqrt (by linarith)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨hbasis, h_lt_hyp_2118, sumDef_264⟩ := matrix_linear_eq_of_sum_lem_24 hG hF hφ hc j b g h_step_hyp_39966 h_ne_zero_hyp_298 one_pos ht (δ := δ)
  refine ⟨_, hbasis, ?_, ?_⟩
  · rw [sumDef_264, h_step_hyp_40382, polynomial_rings_eq_lem_2624, one_pow, one_mul, add_mul]
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_lt_hyp_742.le hneg.le
    have hK := le_abs_self K
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [h_lt_hyp_2118]
    change E < t ^ 2 * P
    rw [polynomial_rings_eq_lem_2624, add_mul]
    have : 0 ≤ A * P := mul_nonneg h_ne_zero_hyp_1368 hP0.le
    have hE := le_abs_self E
    linarith

private lemma exp_iff_lem_4 {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {y : Space2 N}
    (hy : y ∈ C.matrix_linear_nonempty_lem_12) : C.IsExpSumExistsPred δ φ y ↔ ∃ c, C.LinearRecurrenceNs4 y c ∧
      (matrixLinearDef_574 C δ φ y c).1 < n ∧ Real.exp (-(matrixLinearDef_574 C δ φ y c).2.2.2) < (matrixLinearDef_574 C δ φ y c).2.2.1 := by
  have hpos : 0 < matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) := pow_pos (tensor_liouville_lt_lem_26 hy.1) _
  simp only [MatrixLinearClassesNs.IsExpSumExistsPred, matrixLinearDef_574, lt_div_iff₀ hpos]

private def IsExpAbsLtPred (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma abs_lt_lem_438 (m η : ℝ) : IsOpen (IsExpAbsLtPred m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma exp_le_lem_74 (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → IsExpAbsLtPred m η ⊆ IsExpAbsLtPred m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma exp_abs_exists_lem_6 {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private lemma matrix_linear_exists_lem_890 {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {y : Space2 N}
    (hy : y ∈ C.matrix_linear_nonempty_lem_12) (h : C.IsExpSumExistsPred δ φ y) :
    ∃ η > 0, ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ IsExpAbsLtPred n η := by
  obtain ⟨c, hc, h1, h2⟩ := (exp_iff_lem_4 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exp_abs_exists_lem_6 (b := (matrixLinearDef_574 C δ φ y c).2.1) h1 h2
  exact ⟨η, hη, c, hc, h3, h4⟩

private lemma matrix_linear_eventually_of_compact_lem_2 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {S : Set (Space2 N)} (hS : IsCompact S)
    {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 → ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.matrix_linear_nonempty_lem_12 →
      ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', val_fld_128, ht⟩
    have artin_galois_exists_of_submodule_matrix_lem : 0 < min η η' := lt_min hη val_fld_128
    refine ⟨min η η', artin_galois_exists_of_submodule_matrix_lem, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_step_hyp_36306
      obtain ⟨c, hc, h_mem_hyp_2236⟩ := hy h_step_hyp_36306
      exact ⟨c, hc, hmono _ _ artin_galois_exists_of_submodule_matrix_lem (min_le_left _ _) h_mem_hyp_2236⟩
    · filter_upwards [ht] with y hy h_step_hyp_36306
      obtain ⟨c, hc, h_mem_hyp_2236⟩ := hy h_step_hyp_36306
      exact ⟨c, hc, hmono _ _ artin_galois_exists_of_submodule_matrix_lem (min_le_right _ _) h_mem_hyp_2236⟩
  · intro x hx
    obtain ⟨η, hη, c₀, hc₀, h_le_hyp_7466⟩ := h x hx
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := matrix_linear_eventually_lem_156 hG hF hφ hc₀ ((hO η).mem_nhds h_le_hyp_7466)
    refine ⟨interior {y | y ∈ C.matrix_linear_nonempty_lem_12 → ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 matrix_linear_eq_of_mvpoly_poly_lem_12), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma matrix_linear_exists_lem_554 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.matrix_linear_nonempty_lem_12, matrixNormSumDef y = 1 → ∃ η > 0, ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∃ c, C.LinearRecurrenceNs4 y c ∧ matrixLinearDef_574 C δ φ y c ∈ O η := by
  obtain ⟨η, hη, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eventually_of_compact_lem_2 hG hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := tensor_liouville_lt_lem_26 hy.1
  set r : ℝ := Real.sqrt (matrixNormSumDef y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set a : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have ha : a ≠ 0 := by simp [a, hr.ne']
  have hay : a • y ∈ C.matrix_linear_nonempty_lem_12 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have hnorm : matrixNormSumDef (a • y) = 1 := by
    rw [norm_le_lem_182]
    have : ‖a‖ = r⁻¹ := by simp [a, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨c, hc, h_mem_hyp_2236⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhdsSet (a • y) ⟨hay, hnorm⟩ hay
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  have h_step_hyp_19990 : a⁻¹ • a • y = y := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨fun j => a⁻¹ ^ ((1 : ℤ) - C.e) • c j, ?_, ?_⟩
  · have := polynomial_rings_eq_lem_7130 hC ha' hc
    rwa [h_step_hyp_19990] at this
  · have := matrix_linear_eq_lem_11580 hG hF hφ hay c ha' (δ := δ)
    rw [h_step_hyp_19990] at this
    rwa [this]

private lemma matrix_linear_eq_lem_5184 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hP : IsSumIffPred8) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.IsMatrixLinearMemPred60 δ fun _ => a := by
  have h_ne_zero_hyp_34 : IsMatrixLinearNeZeroPred2 (fun _ : Space2 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨m, hm, core_arithmetic_eq_lem_7230⟩ := matrix_linear_exists_lem_554 hG hC hF (C := C) (δ := δ) h_ne_zero_hyp_34
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨c, hc⟩ := (hP N n C.toPair y hy).1
      set j : Fin n := ⟨0, hn⟩
      set K := ∑ i, C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y (c i))
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      set s : ℝ := Real.sqrt (n / (|K| + 1))
      have det_eq_lem_132 : s ^ 2 = n / (|K| + 1) := Real.sq_sqrt (by positivity)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      have hb : schemes_curves_prop_lem_8 C.value y (c j) = ∑ i, (Pi.single j.succ (1 : ℂ) : Fin (n + 1) → ℂ) i • C.mvpolyPolyCoeffDef y c i := by
        simp [Pi.single_apply, Pair.mvpolyPolyCoeffDef]
      obtain ⟨hc', h_step_hyp_9926, hsum⟩ := matrix_linear_eq_of_sum_lem_24 hG hF h_ne_zero_hyp_34 hc j (c j) _ hb (by simp) hs hs
      rw [Function.update_eq_self j (fun i => (s : ℂ) • c i)] at hc' h_step_hyp_9926 hsum
      have hK : C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y (c j)) +
          ∑ i ∈ Finset.univ \ {j}, C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y (c i)) = K := by
        exact (Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)
          (fun i => C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y (c i)))).symm
      have h_step_hyp_1956 : ∑ i, C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y ((s : ℂ) • c i)) = s ^ 2 * K := by
        rw [hsum, ← hK]; ring
      have hg0 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := ((hG C.P (n + 1)).1 _).2.1.2 hc.2
      have h_lt_hyp_2118 : 0 < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y fun i => (s : ℂ) • c i) := by
        rw [h_step_hyp_9926]; simp only [Pi.single_eq_same, norm_one, one_pow, one_mul]; positivity
      have h_eq_hyp_4880 : 0 < (matrixLinearDef_574 C δ (fun _ => 0) y fun i => (s : ℂ) • c i).2.2.1 :=
        div_pos h_lt_hyp_2118 (pow_pos (tensor_liouville_lt_lem_26 hy.1) _)
      refine ⟨_, half_pos h_eq_hyp_4880, _, hc', ?_, half_lt_self h_eq_hyp_4880⟩
      show ∑ i, C.sum_eq_lem_32 δ (fun _ => 0) y (schemes_curves_prop_lem_8 C.field y ((s : ℂ) • c i)) < n
      rw [h_step_hyp_1956, det_eq_lem_132]
      have h1 : n / (|K| + 1) * K ≤ n / (|K| + 1) * |K| :=
        mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
      have h2 : n / (|K| + 1) * |K| < n := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg K]
      linarith)
  refine ⟨-Real.log m, ⟨contDiffOn_const, fun _ _ _ => rfl⟩, fun y hy => ?_⟩
  obtain ⟨c, hc, hsum, hlt⟩ := core_arithmetic_eq_lem_7230 y hy
  have sumDef_264 : ∀ V, C.sum_eq_lem_32 δ (fun _ => -Real.log m) y V = C.sum_eq_lem_32 δ (fun _ => 0) y V := by
    intro V; simp [MatrixLinearClassesNs.sum_eq_lem_32, derivDef_60]
  refine (exp_iff_lem_4 hy).2 ⟨c, hc, ?_, ?_⟩
  · simpa [matrixLinearDef_574, sumDef_264] using hsum
  · simpa [matrixLinearDef_574, Real.exp_log hm] using hlt

private lemma matrix_linear_eventually_lem_108 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    {δ : ℝ} {φ : Space2 N → ℝ} (h : C.IsMatrixLinearMemPred60 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.IsMatrixLinearMemPred60 δ' φ := by
  obtain ⟨η, hη, core_arithmetic_eq_lem_7230⟩ := matrix_linear_exists_lem_554 hG hC hF h.1 (abs_lt_lem_438 n) (exp_le_lem_74 n)
    (fun y hy _ => matrix_linear_exists_lem_890 hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' prop_fld_1140
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := core_arithmetic_eq_lem_7230 y hy
  have h_step_hyp_43902 : ∀ j, 0 ≤ matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j)) := fun j =>
    ((hG N 0).2 y hy.1).2 (schemes_curves_prop_lem_8 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.sum_eq_lem_32 δ' φ y (schemes_curves_prop_lem_8 C.field y (c j)) ≤
      C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) + η * matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j)) := by
    intro j
    set V := schemes_curves_prop_lem_8 C.field y (c j)
    have e : C.sum_eq_lem_32 δ' φ y V = C.sum_eq_lem_32 δ φ y V + (δ' - δ) * (C.sum_eq_lem_32 (δ + 1) φ y V - C.sum_eq_lem_32 δ φ y V) := by
      simp only [MatrixLinearClassesNs.sum_eq_lem_32]; ring
    have a₀ := ((hb₀ y hy).2 V).1
    have a₁ := ((hb₁ y hy).2 V).1
    have k₁ : (δ' - δ) * (C.sum_eq_lem_32 (δ + 1) φ y V - C.sum_eq_lem_32 δ φ y V) ≤ |δ' - δ| * ((|b₀| + |b₁|) * matrixNormDef y V) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_step_hyp_43902 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * matrixNormDef y V) ≤ η * matrixNormDef y V := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right prop_fld_1140.le (h_step_hyp_43902 j)
    linarith
  have hsum : ∑ j, C.sum_eq_lem_32 δ' φ y (schemes_curves_prop_lem_8 C.field y (c j)) ≤ ∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) +
      η * |∑ j, matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_hyp_43902 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (exp_iff_lem_4 hy).2 ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [matrixLinearDef_574]; linarith)) h2

private lemma matrix_linear_prop_lem_1732 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) {a : ℂ} (ha : a ≠ 0)
    (h : C.IsExpSumExistsPred δ φ y) : C.IsExpSumExistsPred δ φ (a • y) := by
  obtain ⟨c, hc, h1, h2⟩ := (exp_iff_lem_4 hy).1 h
  have hay : a • y ∈ C.matrix_linear_nonempty_lem_12 := ((hC N n C.toCone).2.2 y hy).1 a ha |>.1
  have e := matrix_linear_eq_lem_11580 hG hF hφ hy c ha (δ := δ)
  refine (exp_iff_lem_4 hay).2 ⟨_, polynomial_rings_eq_lem_7130 hC ha hc, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma matrix_linear_eventually_of_compact_lem (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {S : Set (Space2 N)} (hSC : S ⊆ C.matrix_linear_nonempty_lem_12) (hS : IsCompact S)
    (h : ∀ y ∈ S, C.IsExpSumExistsPred δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.ConvexMeasureConeNs6 y V → derivDef_60 ψ y V ≤ derivDef_60 φ y V + η * matrixNormDef y V) → C.IsExpSumExistsPred δ ψ y := by
  obtain ⟨η, hη, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eventually_of_compact_lem_2 hG hF hφ hS (abs_lt_lem_438 n)
    (exp_le_lem_74 n) (fun y hy => matrix_linear_exists_lem_890 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with y hy h_step_hyp_36306 ψ hψ h_le_hyp_790
  obtain ⟨c, hc, h1, h2⟩ := hy h_step_hyp_36306
  have h_step_hyp_43902 : ∀ j, 0 ≤ matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j)) := fun j =>
    ((hG N 0).2 y h_step_hyp_36306.1).2 (schemes_curves_prop_lem_8 C.field y (c j)) |>.2.1
  have hj : ∀ j, C.sum_eq_lem_32 δ ψ y (schemes_curves_prop_lem_8 C.field y (c j)) ≤
      C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) + η * matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j)) := by
    intro j
    have := h_le_hyp_790 (schemes_curves_prop_lem_8 C.field y (c j)) ((C.fibre y h_step_hyp_36306).1 (c j))
    simp only [MatrixLinearClassesNs.sum_eq_lem_32]; linarith
  have hsum : ∑ j, C.sum_eq_lem_32 δ ψ y (schemes_curves_prop_lem_8 C.field y (c j)) ≤ ∑ j, C.sum_eq_lem_32 δ φ y (schemes_curves_prop_lem_8 C.field y (c j)) +
      η * |∑ j, matrixNormDef y (schemes_curves_prop_lem_8 C.field y (c j))| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_hyp_43902 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) := pow_pos (tensor_liouville_lt_lem_26 h_step_hyp_36306.1) _
  refine ⟨c, hc, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * matrixNormSumDef y ^ ((n + 1) * (C.k + 1)) < matrixMatrixDef_4 (C.mvpolyPolyCoeffDef y c) := by
    have := h2; simp only [matrixLinearDef_574] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem matrix_linear_eq_lem_12880 : PolynomialRingsNs186 := by
  intro hG hC hP hF N n C δ hn
  refine ⟨matrix_linear_eq_lem_5184 hG hC hP hF δ hn, fun φ hφ => matrix_linear_eventually_lem_108 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun a ha h => matrix_linear_prop_lem_1732 hG hC hF hφ hy ha h,
      matrix_linear_prop_lem_2572 hG hP hF hφ hn hy, fun V hV hneg => matrix_linear_prop_lem_2110 hG hP hF hφ hn hy hV hneg⟩,
    fun φ hφ S hSC hS h => matrix_linear_eventually_of_compact_lem hG hF hφ hSC hS h⟩

end Arithmetic2.Hyperbolic.Log2
