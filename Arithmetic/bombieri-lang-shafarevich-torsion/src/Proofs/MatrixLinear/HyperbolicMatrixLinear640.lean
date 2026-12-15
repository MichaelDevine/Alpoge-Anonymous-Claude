import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs980NormLe182

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic

open Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs186.MatrixLinearNs980

variable {N n : ℕ}

private def matrixLinearDef_640 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (y : Space2 N) (V : Fin n → Space2 N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.sum_eq_lem_32 δ φ y (V j), ∑ j, matrixNormDef y (V j),
    matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N) / matrixNormSumDef y ^ (n + 1), φ y)

private lemma complex_analytic_prop_lem_40 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) {C : Cone N n} {y : Space2 N}
    {V : Fin n → Space2 N} {c : ℂ} (hc : c ≠ 0) (h : C.IsFrame y (Fin.cons y V)) :
    C.IsFrame (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have mvpoly_poly_supp_mem_lem_114 := ((hC N n C).2.2 y hy).1 c hc
  rw [matrix_linear_eq_lem_34]
  refine ⟨mvpoly_poly_supp_mem_lem_114.1, fun a => ?_, ?_⟩
  · intro j
    have := mvpoly_poly_supp_mem_lem_114.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → Space2 N))).2.1
    rw [← hg', norm_eq_lem_30 hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma matrix_linear_eq_lem_8046 (hG : CoreArithmeticStruct482) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (V : Fin n → Space2 N)
    {c : ℂ} (hc : c ≠ 0) : matrixLinearDef_640 C δ φ (c • y) (c • V) = matrixLinearDef_640 C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have sumDef_264 := ((hb y hy).2 · |>.2.2 c 0 hc)
  have h_step_hyp_43902 := fun W : Space2 N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := tensor_liouville_lt_lem_26 hy.1
  simp only [matrixLinearDef_640, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using sumDef_264 (V j)
  · simpa using h_step_hyp_43902 (V j)
  · rw [matrix_linear_eq_lem_34, norm_eq_lem_30 hG, norm_le_lem_182]
    field_simp
    ring

private lemma cont_abs_mem_lem (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {p : Space2 N × (Fin n → Space2 N)} (hp : p.1 ∈ C.matrix_linear_nonempty_lem_12) :
    ContinuousWithinAt (fun q : Space2 N × (Fin n → Space2 N) => matrixLinearDef_640 C δ φ q.1 q.2)
      {q | q.1 ∈ C.matrix_linear_nonempty_lem_12} p := by
  obtain ⟨⟨H, h_ne_zero_hyp_124, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [matrixLinearDef_640]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have core_arithmetic_prop_lem_2620 : ContinuousWithinAt (fun q : Space2 N × (Fin n → Space2 N) => (H q.1, q.2))
        {q | q.1 ∈ C.matrix_linear_nonempty_lem_12} p :=
      ((h_ne_zero_hyp_124 p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → Space2 N) =>
        ∑ j, convexMeasureDef_116 (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        matrix_eq_of_cont_lem.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt core_arithmetic_prop_lem_2620).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have h_step_hyp_18170 : ContinuousAt (fun q : Space2 N × (Fin n → Space2 N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : Space2 N × Space2 N => matrixNormDef q.1 q.2) ∘
        fun q : Space2 N × (Fin n → Space2 N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (cont_eq_lem_358 (V := p.2 j) hy) h_step_hyp_18170
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : Space2 N × (Fin n → Space2 N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → Space2 N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((cont_matrix_det_ne_zero_lem.comp hcons).continuousAt).div
      ((cont_eq_lem_56.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (tensor_liouville_lt_lem_26 hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma matrix_linear_eventually_lem_98 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y₀ : Space2 N}
    {V₀ : Fin n → Space2 N} (h₀ : C.IsFrame y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (matrixLinearDef_640 C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.matrix_linear_nonempty_lem_12 → ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.matrix_linear_nonempty_lem_12 := h₀.1
  obtain ⟨-, -, h_eq_hyp_934⟩ := hC N n C.toCone
  obtain ⟨-, -, -, h_step_hyp_260, hcover⟩ := h_eq_hyp_934 y₀ hy₀
  obtain ⟨χ, hχ, h_eq_hyp_5496, hfr⟩ := h_step_hyp_260 V₀ h₀
  obtain ⟨h_le_hyp_8654, h_le_hyp_11524⟩ := Fin.cons_injective2 h_eq_hyp_5496
  set g : Space2 n → Space2 N × (Fin n → Space2 N) := fun t => (χ t, fun j => fderiv ℂ χ t (convexMeasureDef_898 j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, h_le_hyp_8654, Prod.mk.injEq, true_and]
    exact h_le_hyp_11524
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have h_step_hyp_46626 : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.matrix_linear_nonempty_lem_12}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : Space2 n), matrixLinearDef_640 C δ φ (g t).1 (g t).2 ∈ O :=
    ((cont_abs_mem_lem hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp h_step_hyp_46626) hO
  have hW : {t | C.IsFrame (χ t) (derivDef_128 χ t) ∧ matrixLinearDef_640 C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ h_le_hyp_8654 hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, h_mem_hyp_2992⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (convexMeasureDef_898 j), complex_analytic_prop_lem_40 hG hC hc htF, ?_⟩
  rw [matrix_linear_eq_lem_8046 hG hF hφ htF.1 _ hc]
  exact h_mem_hyp_2992

private lemma norm_eq_lem_166 (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (c : ℂ) (V : Space2 N) :
    C.sum_eq_lem_32 δ φ y (c • V) = ‖c‖ ^ 2 * C.sum_eq_lem_32 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [convexMeasureDef_116, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma matrix_linear_eq_zero_lem_832 (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) (a : ℂ) : C.sum_eq_lem_32 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := norm_eq_lem_166 hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma sum_exists_lem_322 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} {δ : ℝ} (hn : 0 < n) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) :
    ∃ V, C.IsFrame y (Fin.cons y V) ∧ ∑ j, C.sum_eq_lem_32 δ (fun _ => 0) y (V j) < n := by
  have hφ : IsMatrixLinearNeZeroPred2 (fun _ : Space2 N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, h_step_hyp_53970⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.sum_eq_lem_32 δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have polynomial_rings_eq_lem_2624 : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have h_lt_hyp_462 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have diff_det_eq_of_matrix_lem_6 : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, h_lt_hyp_462.ne']
  obtain ⟨hli, -⟩ := lin_indep_det_eq_of_matrix_lem hG h_step_hyp_53970.2.2 _ diff_det_eq_of_matrix_lem_6
  have sumDef_588 : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → Space2 N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → Space2 N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, sumDef_588 ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using h_step_hyp_53970.2.1 0
    · simpa using matrix_linear_prop_lem_198 (h_step_hyp_53970.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.sum_eq_lem_32 δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_eq_lem_166 hF hφ hy]
      simp [Complex.norm_real, abs_of_pos h_lt_hyp_462]
    rw [hsum, polynomial_rings_eq_lem_2624]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma matrix_linear_prop_lem_2110 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) {V : Space2 N}
    (hV : C.ConvexMeasureConeNs6 y V) (hneg : C.sum_eq_lem_32 δ φ y V < 0) : C.IsExpSumExistsPred δ φ y := by
  have h_eq_hyp_934 := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, h_step_hyp_53970⟩ := h_eq_hyp_934.2.1
  set B : Fin (n + 1) → Space2 N := Fin.cons y V₀ with h_step_hyp_21066
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h_eq_hyp_934.2.2.1 B h_step_hyp_53970 V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, matrix_linear_eq_zero_lem_832 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.sum_eq_lem_32 δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.sum_eq_lem_32 δ φ y (V₀ i)
  set E := Real.exp (-φ y) * matrixNormSumDef y ^ (n + 1)
  have hg : 0 < matrixMatrixDef_4 B := ((hG N (n + 1)).1 B).2.1.mpr h_step_hyp_53970.2.2
  set P := ‖a k‖ ^ 2 * matrixMatrixDef_4 B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have h_ne_zero_hyp_1368 : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have h_ne_zero_hyp_604 : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg h_ne_zero_hyp_1368 h_ne_zero_hyp_604
  have polynomial_rings_eq_of_mvpoly_poly_lem_1140 : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_ne_zero_hyp_604 hneg.le
    have hK := le_abs_self K
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg h_ne_zero_hyp_1368 hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have polynomial_rings_eq_lem_2624 : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → Space2 N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have diff_det_eq_of_matrix_lem_6 : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have sumDef_588 : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → Space2 N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → Space2 N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have h_lt_hyp_462 : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have h_matrix_det_eq_zero_hyp : M.det ≠ 0 := by rw [diff_det_eq_of_matrix_lem_6]; exact mul_ne_zero (by exact_mod_cast h_lt_hyp_462.ne') hj
  obtain ⟨hli, h_step_hyp_9926⟩ := lin_indep_det_eq_of_matrix_lem hG h_step_hyp_53970.2.2 M h_matrix_det_eq_zero_hyp
  rw [sumDef_588] at hli h_step_hyp_9926
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using h_step_hyp_53970.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using matrix_linear_prop_lem_198 hV (t : ℂ)
      · simpa [W, h, B] using h_step_hyp_53970.2.1 i'.succ
  · have h_det_eq_hyp_6 : (fun i => C.sum_eq_lem_32 δ φ y (W i)) =
        Function.update (fun i => C.sum_eq_lem_32 δ φ y (V₀ i)) j (C.sum_eq_lem_32 δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.sum_eq_lem_32 δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.sum_eq_lem_32 δ φ y (W i) = C.sum_eq_lem_32 δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.sum_eq_lem_32 δ φ y (W i) = ∑ i, (fun i => C.sum_eq_lem_32 δ φ y (W i)) i from rfl, h_det_eq_hyp_6,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, norm_eq_lem_166 hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_hyp_462, polynomial_rings_eq_lem_2624]
    linarith
  · rw [h_step_hyp_9926, diff_det_eq_of_matrix_lem_6, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_hyp_462, polynomial_rings_eq_lem_2624,
      mul_assoc]
    exact hsP


private lemma exp_iff_lem_18 {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {y : Space2 N}
    (hy : y ∈ C.matrix_linear_nonempty_lem_12) : C.IsExpSumExistsPred δ φ y ↔ ∃ V, C.IsFrame y (Fin.cons y V) ∧
      (matrixLinearDef_640 C δ φ y V).1 < n ∧ Real.exp (-(matrixLinearDef_640 C δ φ y V).2.2.2) < (matrixLinearDef_640 C δ φ y V).2.2.1 := by
  have hpos : 0 < matrixNormSumDef y ^ (n + 1) := pow_pos (tensor_liouville_lt_lem_26 hy.1) _
  simp only [MatrixLinearClassesNs.IsExpSumExistsPred, matrixLinearDef_640, lt_div_iff₀ hpos]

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

private lemma matrix_linear_exists_lem_890 {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {y : Space2 N}
    (hy : y ∈ C.matrix_linear_nonempty_lem_12) (h : C.IsExpSumExistsPred δ φ y) :
    ∃ η > 0, ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ IsExpAbsLtPred n η := by
  obtain ⟨V, hV, h1, h2⟩ := (exp_iff_lem_18 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := exp_abs_exists_lem_6 (b := (matrixLinearDef_640 C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma matrix_linear_eventually_of_compact_lem_2 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {S : Set (Space2 N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 →
      ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.matrix_linear_nonempty_lem_12 →
      ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', val_fld_128, ht⟩
    have artin_galois_exists_of_submodule_matrix_lem : 0 < min η η' := lt_min hη val_fld_128
    refine ⟨min η η', artin_galois_exists_of_submodule_matrix_lem, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy h_step_hyp_36306
      obtain ⟨V, hV, h_step_hyp_39134⟩ := hy h_step_hyp_36306
      exact ⟨V, hV, hmono _ _ artin_galois_exists_of_submodule_matrix_lem (min_le_left _ _) h_step_hyp_39134⟩
    · filter_upwards [ht] with y hy h_step_hyp_36306
      obtain ⟨V, hV, h_step_hyp_39134⟩ := hy h_step_hyp_36306
      exact ⟨V, hV, hmono _ _ artin_galois_exists_of_submodule_matrix_lem (min_le_right _ _) h_step_hyp_39134⟩
  · intro x hx
    obtain ⟨η, hη, V₀, h_step_hyp_53970, h_le_hyp_7466⟩ := h x hx
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := matrix_linear_eventually_lem_98 hG hC hF hφ h_step_hyp_53970 ((hO η).mem_nhds h_le_hyp_7466)
    refine ⟨interior {y | y ∈ C.matrix_linear_nonempty_lem_12 → ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 matrix_linear_eq_of_mvpoly_poly_lem_12), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma matrix_linear_exists_lem_554 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.matrix_linear_nonempty_lem_12, matrixNormSumDef y = 1 → ∃ η > 0, ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.matrix_linear_nonempty_lem_12, ∃ V, C.IsFrame y (Fin.cons y V) ∧ matrixLinearDef_640 C δ φ y V ∈ O η := by
  obtain ⟨η, hη, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eventually_of_compact_lem_2 hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := tensor_liouville_lt_lem_26 hy.1
  set r : ℝ := Real.sqrt (matrixNormSumDef y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_mem_hyp_4048 : c • y ∈ C.matrix_linear_nonempty_lem_12 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : matrixNormSumDef (c • y) = 1 := by
    rw [norm_le_lem_182]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, h_step_hyp_39134⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhdsSet (c • y) ⟨h_mem_hyp_4048, hnorm⟩ h_mem_hyp_4048
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have h_step_hyp_19990 : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := complex_analytic_prop_lem_40 hG hC hc' hV
    rwa [h_step_hyp_19990] at this
  · have := matrix_linear_eq_lem_8046 hG hF hφ h_mem_hyp_4048 V hc' (δ := δ)
    rw [h_step_hyp_19990] at this
    rwa [this]

private lemma matrix_linear_eq_lem_13952 (C : MatrixLinearClassesNs N n) (δ a : ℝ) (y V : Space2 N) :
    C.sum_eq_lem_32 δ (fun _ => a) y V = C.sum_eq_lem_32 δ (fun _ => 0) y V := by
  simp [MatrixLinearClassesNs.sum_eq_lem_32, derivDef_60]

private lemma matrix_linear_exists_lem_1028 (a : ℝ) : IsMatrixLinearNeZeroPred2 (fun _ : Space2 N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma matrix_linear_eq_lem_5184 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.IsMatrixLinearMemPred60 δ fun _ => a := by
  obtain ⟨m, hm, core_arithmetic_eq_lem_7230⟩ := matrix_linear_exists_lem_554 hG hC hF (C := C) (δ := δ) (matrix_linear_exists_lem_1028 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := sum_exists_lem_322 hG hC hF (δ := δ) hn hy
      have h_step_hyp_9926 : 0 < matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have h_eq_hyp_4880 : 0 < (matrixLinearDef_640 C δ (fun _ => 0) y V).2.2.1 :=
        div_pos h_step_hyp_9926 (pow_pos (tensor_liouville_lt_lem_26 hy.1) _)
      exact ⟨_, half_pos h_eq_hyp_4880, V, hV, hsum, half_lt_self h_eq_hyp_4880⟩)
  refine ⟨-Real.log m, matrix_linear_exists_lem_1028 _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := core_arithmetic_eq_lem_7230 y hy
  refine (exp_iff_lem_18 hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [matrixLinearDef_640, matrix_linear_eq_lem_13952] using hsum
  · simpa [matrixLinearDef_640, Real.exp_log hm] using hlt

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
  obtain ⟨V, hV, h1, h2⟩ := core_arithmetic_eq_lem_7230 y hy
  have h_step_hyp_43902 : ∀ j, 0 ≤ matrixNormDef y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.sum_eq_lem_32 δ' φ y (V j) ≤ C.sum_eq_lem_32 δ φ y (V j) + η * matrixNormDef y (V j) := by
    intro j
    have e : C.sum_eq_lem_32 δ' φ y (V j) = C.sum_eq_lem_32 δ φ y (V j) +
        (δ' - δ) * (C.sum_eq_lem_32 (δ + 1) φ y (V j) - C.sum_eq_lem_32 δ φ y (V j)) := by
      simp only [MatrixLinearClassesNs.sum_eq_lem_32]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.sum_eq_lem_32 (δ + 1) φ y (V j) - C.sum_eq_lem_32 δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * matrixNormDef y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [h_step_hyp_43902 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * matrixNormDef y (V j)) ≤ η * matrixNormDef y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right prop_fld_1140.le (h_step_hyp_43902 j)
    linarith
  have hsum : ∑ j, C.sum_eq_lem_32 δ' φ y (V j) ≤ ∑ j, C.sum_eq_lem_32 δ φ y (V j) + η * |∑ j, matrixNormDef y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_hyp_43902 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (exp_iff_lem_18 hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [matrixLinearDef_640]; linarith)) h2

private lemma matrix_linear_prop_lem_1732 (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2) {C : MatrixLinearClassesNs N n} {δ : ℝ}
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {y : Space2 N} (hy : y ∈ C.matrix_linear_nonempty_lem_12) {c : ℂ} (hc : c ≠ 0)
    (h : C.IsExpSumExistsPred δ φ y) : C.IsExpSumExistsPred δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (exp_iff_lem_18 hy).1 h
  have h_mem_hyp_4048 : c • y ∈ C.matrix_linear_nonempty_lem_12 := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := matrix_linear_eq_lem_8046 hG hF hφ hy V hc (δ := δ)
  refine (exp_iff_lem_18 h_mem_hyp_4048).2 ⟨c • V, complex_analytic_prop_lem_40 hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma matrix_linear_eventually_of_compact_lem (hG : CoreArithmeticStruct482) (hC : IsMvpolyPolyCompactIffPred) (hF : IsContMatrixAbsExistsPred2)
    {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {S : Set (Space2 N)}
    (hSC : S ⊆ C.matrix_linear_nonempty_lem_12) (hS : IsCompact S) (h : ∀ y ∈ S, C.IsExpSumExistsPred δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.matrix_linear_nonempty_lem_12 → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.ConvexMeasureConeNs6 y V → derivDef_60 ψ y V ≤ derivDef_60 φ y V + η * matrixNormDef y V) → C.IsExpSumExistsPred δ ψ y := by
  obtain ⟨η, hη, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := matrix_linear_eventually_of_compact_lem_2 hG hC hF hφ hS (abs_lt_lem_438 n)
    (exp_le_lem_74 n) (fun y hy => matrix_linear_exists_lem_890 (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with y hy h_step_hyp_36306 ψ hψ h_le_hyp_790
  obtain ⟨V, hV, h1, h2⟩ := hy h_step_hyp_36306
  have h_step_hyp_43902 : ∀ j, 0 ≤ matrixNormDef y (V j) := fun j => ((hG N 0).2 y h_step_hyp_36306.1).2 (V j) |>.2.1
  have hj : ∀ j, C.sum_eq_lem_32 δ ψ y (V j) ≤ C.sum_eq_lem_32 δ φ y (V j) + η * matrixNormDef y (V j) := by
    intro j
    have := h_le_hyp_790 (V j) (by simpa using hV.2.1 j.succ)
    simp only [MatrixLinearClassesNs.sum_eq_lem_32]; linarith
  have hsum : ∑ j, C.sum_eq_lem_32 δ ψ y (V j) ≤ ∑ j, C.sum_eq_lem_32 δ φ y (V j) + η * |∑ j, matrixNormDef y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => h_step_hyp_43902 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < matrixNormSumDef y ^ (n + 1) := pow_pos (tensor_liouville_lt_lem_26 h_step_hyp_36306.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * matrixNormSumDef y ^ (n + 1) < matrixMatrixDef_4 (Fin.cons y V : Fin (n + 1) → Space2 N) := by
    have := h2; simp only [matrixLinearDef_640] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem matrix_linear_eq_lem_12880 : PolynomialRingsNs186 := by
  intro hG hC hF N n C δ hn
  refine ⟨matrix_linear_eq_lem_5184 hG hC hF δ hn, fun φ hφ => matrix_linear_eventually_lem_108 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => matrix_linear_prop_lem_1732 hG hC hF hφ hy hc h,
      fun V hV hneg => matrix_linear_prop_lem_2110 hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => matrix_linear_eventually_of_compact_lem hG hC hF hφ hSC hS h⟩

end Arithmetic2.Hyperbolic
