import Proofs.MatrixLinear.LMatrixMatrix250

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def CoreArithmeticNs1650 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • sumDef L y (e i)
variable (L) in
def sumDef_200 (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + matrixDef_210 L y *ᵥ e j)
theorem MatrixLinearNs2470.coreArithmeticDef_42 (o : MatrixLinearNs2470 L y e) (i : ι) : ad L ℝ (sumDef L y (e i)) *ᵥ e i = e i := by
  rw [sumDef, matrix_linear_eq_zero_lem_1314, smul_mulVec, o.sl2]; module
theorem MatrixLinearNs2470.IsCoreArithmeticLePred4 (o : MatrixLinearNs2470 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (sumDef L y (e i)) *ᵥ e j = 0 := by
  rw [sumDef, matrix_linear_eq_zero_lem_1314, smul_mulVec, matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.polynomialRingsDef_124 i j).1, matrix_eq_lem_1910 _ (e j),
    (o.polynomialRingsDef_124 j i).2 d.symm]
  simp
theorem MatrixLinearNs2470.matrix_linear_mem_lem_16 (o : MatrixLinearNs2470 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ e j = τ j • e j := by
  rw [CoreArithmeticNs1650, sum_mem_lem_2116, sum_mulVec, sum_eq_single j (fun i _ d => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, o.IsCoreArithmeticLePred4 d, smul_zero]) (by simp), matrix_linear_eq_zero_lem_1314,
    smul_mulVec, o.coreArithmeticDef_42]
variable (h : y ∈ matrix_linear_nonempty_lem_12 L)
include h
theorem matrix_linear_eq_lem_6326 (τ : ι → ℝ) : MatrixLinearNs2128 L y (CoreArithmeticNs1650 L y e τ) := by
  rw [MatrixLinearNs2128, CoreArithmeticNs1650, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, sum_exists_lem_280 h, smul_neg]
theorem matrix_linear_eq_lem_10694 : matrixDef_210 L y *ᵥ sumDef_200 L y e = sumDef_200 L y e := by
  simp only [sumDef_200, mulVec_sub, matrix_eq_lem_2460, mulVec_sum, mulVec_add, coeff_abs_eq_zero_lem h, add_comm]
namespace MatrixLinearNs2470
variable (o : MatrixLinearNs2470 L y e) (τ : ι → ℝ)
include o
theorem coreArithmeticDef_20 (j : ι) : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ matrixDef_210 L y *ᵥ e j = -τ j • matrixDef_210 L y *ᵥ e j := (matrix_linear_eq_lem_6326 h τ).norm_le_of_matrix_abs_lem_2 h (o.matrix_linear_mem_lem_16 τ j)
theorem matrix_linear_eq_lem_20 (i : ι) : ad L ℝ (sumDef_200 L y e) *ᵥ matrixDef_210 L y *ᵥ e i = 0 := by
  rw [← matrix_linear_eq_lem_10694 h, ← (matrix_linear_eq_lem_8440 h.1).matrix_linear_le_of_matrix_lem_2, show ad L ℝ (sumDef_200 L y e) *ᵥ e i = 0 from o.IsCombinatoricsGraphLtPred14 i, mulVec_zero]
theorem tensorLiouvilleDef_12 : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ sumDef_200 L y e = (0 : ℝ) • sumDef_200 L y e := by
  rw [matrix_eq_lem_1910, CoreArithmeticNs1650, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [sumDef, mulVec_smul, mulVec_smul, matrix_linear_eq_lem_128, o.matrix_linear_eq_lem_20 h, show ad L ℝ (sumDef_200 L y e) *ᵥ e i = 0 from o.IsCombinatoricsGraphLtPred14 i, sum_eq_zero_lem_176]
  simp
theorem complexAnalyticDef_2 (τ' : ι → ℝ) : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ CoreArithmeticNs1650 L y e τ' = 0 := by
  nth_rw 2 [CoreArithmeticNs1650]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [sumDef, mulVec_smul, mulVec_smul, matrix_linear_eq_lem_7748 (o.matrix_linear_mem_lem_16 τ i) (o.coreArithmeticDef_20 h τ i)]; simp
theorem matrix_linear_exists_lem_20 (c : MatrixLinearNs1762 (matrixMatrixDef_250 L y) (ad L ℝ (CoreArithmeticNs1650 L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • sumDef_200 L y e + ∑ i, (f (τ i) • e i + f (-τ i) • matrixDef_210 L y *ᵥ e i) := by
  rw [← c.matrix_linear_exists_lem_20 (o.tensorLiouvilleDef_12 h τ), sumDef_200, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.matrix_linear_exists_lem_20 (o.matrix_linear_mem_lem_16 τ _), c.matrix_linear_exists_lem_20 (o.coreArithmeticDef_20 h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (matrix_linear_eq_lem_6326 h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.tensorLiouvilleDef_12 h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.matrix_linear_mem_lem_16 τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.coreArithmeticDef_20 h τ i⟩)))) k d
theorem suppSumProdDef (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((matrix_linear_eq_lem_6326 h τ).norm_le_of_matrix_abs_lem_2 h k) fun q => d (by rw [← coeff_abs_eq_zero_lem h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (CoreArithmeticNs1650 L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) ((matrix_linear_eq_lem_6326 (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (matrix_linear_eq_lem_7748 k (matrix_linear_eq_lem_7748 k (matrix_linear_eq_lem_7748 k q))) d,
    o.suppSumProdDef h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem witt_subspace_exists_lem_2 (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, matrixDef_210 L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.matrix_linear_mem_lem_16, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.coreArithmeticDef_20 h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem matrix_linear_eq_of_abs_lem_16 (t : ∀ i, |τ i| < 1) : (matrixMatrixDef_250 L y * (1 - ad L ℝ (CoreArithmeticNs1650 L y e τ))).PosDef := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) ((matrix_linear_eq_lem_6326 (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end MatrixLinearNs2470
omit h in
theorem complex_analytic_eq_lem_660 {Q : Matrix (Fin n) (Fin n) ℝ} (c : MatrixLinearNs1762 Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem matrix_exp_eq_lem (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem MatrixLinearNs2470.sum_eq_lem_20 (o : MatrixLinearNs2470 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (CoreArithmeticNs1650 L y e τ)) *ᵥ exp (ad L ℝ (CoreArithmeticNs1650 L y e l)) *ᵥ y = (1 + ad L ℝ (CoreArithmeticNs1650 L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) ((matrix_linear_eq_lem_6326 (e := e) h l).sym h)
  have := o.matrix_linear_exists_lem_20 h l c 1
  rw [map_one, one_mulVec] at this
  rw [(complex_analytic_eq_lem_660 c).1, o.matrix_linear_exists_lem_20 h, congrArg (1 + ad L ℝ (CoreArithmeticNs1650 L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.matrix_linear_mem_lem_16, o.coreArithmeticDef_20 h, o.tensorLiouvilleDef_12 h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • matrixDef_210 L y *ᵥ e i
theorem MatrixLinearNs2128.ex (p : MatrixLinearNs2128 L y Y) : MatrixLinearNs2814 L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * matrixDef_210 L y = matrixDef_210 L y * exp (-ad L ℝ Y) ∧
    (matrixMatrixDef_250 L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  rw [(complex_analytic_eq_lem_660 c).1, (complex_analytic_eq_lem_660 c).2]
  refine ⟨c.propIndicator (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (matrixDef_478 L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (matrixDef_478 L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.absDef_436 c (fun _ _ _ k => p.norm_le_of_matrix_abs_lem_2 h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.matrix_linear_exists_lem_20 (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.absDef_436 c (φ := (a + ·)) fun _ _ _ k' => matrix_linear_eq_lem_7748 k k', c.matrix_linear_exists_lem_20 k, matrix_linear_eq_zero_lem_1314, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem MatrixLinearNs2128.matrix_linear_exists_lem_1366 (p : MatrixLinearNs2128 L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ matrix_linear_nonempty_lem_12 L := (p.ex h).1.matrix_linear_nonempty_lem_12 (matrix_exp_eq_lem _) h
theorem matrix_linear_le_lem_378 (h' : y' ∈ matrix_linear_nonempty_lem_12 L) : ∃ Y, MatrixLinearNs2128 L y Y ∧ ∃ z ∈ matrix_linear_nonempty_lem_12 L, matrixDef_210 L z = matrixDef_210 L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (matrixMatrixDef_250 L y * (matrixDef_210 L y' * matrixDef_210 L y)).PosDef := by
    have := (matrix_linear_eq_lem_5762 h').conjTranspose_mul_mul_same (B := matrixDef_210 L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_4560 h.1)))
    change ((matrixDef_210 L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [matrixMatrixDef_250]
    linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_3284 h * matrixDef_210 L y' * matrixDef_210 L y
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (T := matrixDef_210 L y' * matrixDef_210 L y) (by
    have : (matrixMatrixDef_250 L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (matrixMatrixDef_250 L y)ᵀ = _ from (matrix_linear_eq_lem_5762 h).1] at this)
  have mvpolyPolyIdealDef_138 : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a m; matrix_linear_lt_lem_284 (matrix_linear_eq_lem_5762 h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := matrix_linear_exists_of_matrix_lem_38 h (δ := c.F f) (c.propIndicator (f := (matrixDef_478 L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ matrixDef_478 L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.absDef_436 c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((matrix_linear_eq_lem_8440 h'.1).mul (matrix_linear_eq_lem_8440 h.1)).matrix_linear_le_of_matrix_lem_2, k, k', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul],
        c.matrix_linear_exists_lem_20 k, matrix_linear_eq_zero_lem_1314, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (mvpolyPolyIdealDef_138 a m).ne' (mvpolyPolyIdealDef_138 x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : MatrixLinearNs2128 L y Y := matrix_inj_exists_lem h (by
    have := c.absDef_436 c (M := matrixDef_210 L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, coeff_abs_eq_zero_lem h, eq_inv_smul_iff₀ (mvpolyPolyIdealDef_138 a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, coeff_abs_eq_zero_lem h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(matrix_linear_eq_lem_8440 h.1).matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_4560 h.1), matrix_linear_eq_lem_11984, mul_assoc, this, ← mul_assoc, matrix_linear_eq_lem_4560 h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = matrixDef_210 L y' * matrixDef_210 L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (mvpolyPolyIdealDef_138 x w))).trans c.id
  have i := matrix_exp_eq_lem (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.core_arithmetic_eq_lem_90 i).matrix_linear_nonempty_lem_12 i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.core_arithmetic_eq_lem_90 i).matrixDef_210 i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * matrixDef_210 L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    matrixDef_210 L y * i' - exp (-ad L ℝ Y) * g * matrixDef_210 L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * matrixDef_210 L y' * matrix_linear_eq_lem_4560 h.1 * exp (ad L ℝ Y)
theorem MatrixLinearNs2128.cont_measurable_norm_eq_lem (p : MatrixLinearNs2128 L y Y) (t : matrixDef_210 L z = matrixDef_210 L y) : matrixDef_210 L y * matrixDef_210 L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.matrixDef_210 (matrix_exp_eq_lem _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_4560 h.1, one_mul]
theorem matrix_linear_eq_lem_6750 (p : MatrixLinearNs2128 L y Y) (p' : MatrixLinearNs2128 L y Y') (t : matrixDef_210 L z = matrixDef_210 L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have s := (p.cont_measurable_norm_eq_lem h rfl).symm.trans (k ▸ p'.cont_measurable_norm_eq_lem h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.matrix_linear_exists_lem_20 w (Real.exp ∘ Neg.neg)
    rw [← (complex_analytic_eq_lem_660 c).2] at w'
    refine (matrix_linear_lt_lem_284 (matrix_linear_eq_lem_5762 h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (matrix_exp_eq_lem (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (matrix_exp_eq_lem _), one_mulVec]

end PureShimura.L
