import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Arithmetic2.Hyperbolic

private theorem tensor_liouville_eq_lem_412 {N : ℕ} (v : Space2 N) : (matrixNormSumDef v : ℂ) = star v ⬝ᵥ v := by
  simp only [matrixNormSumDef, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem polynomial_rings_le_lem_1180 {N : ℕ} (v : Space2 N) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem tensor_liouville_lt_lem_26 {N : ℕ} {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  refine (polynomial_rings_le_lem_1180 y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← tensor_liouville_eq_lem_412, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem det_prod_eq_of_matrix_lem_6 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem det_prod_eq_of_matrix_lem {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem det_eq_of_matrix_lem_2 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (det_prod_eq_of_matrix_lem_6 A C).trans (det_prod_eq_of_matrix_lem A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem det_eq_lem_334 {N k : ℕ} (B : Fin k → Space2 N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (matrixNormSumDef (mvpolyPolyMvpolyDef B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, det_eq_of_matrix_lem_2]
  unfold matrixNormSumDef
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (mvpolyPolyMvpolyDef B p) := by
    rw [mvpolyPolyMvpolyDef, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = mvpolyPolyMvpolyDef B p := by
    rw [mvpolyPolyMvpolyDef, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem matrix_linear_eq_lem_10734 {N k : ℕ} (B : Fin k → Space2 N) :
    (k.factorial : ℝ) * matrixMatrixDef_4 B = matrixNormSumDef (mvpolyPolyMvpolyDef B) := by
  have h := congrArg Complex.re (det_eq_lem_334 B)
  simpa [matrixMatrixDef_4] using h

private theorem lin_indep_iff_lem_10 {N k : ℕ} (B : Fin k → Space2 N) : 0 < matrixMatrixDef_4 B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ matrixMatrixDef_4 B := by
    have h := matrix_linear_eq_lem_10734 B
    have : 0 ≤ matrixNormSumDef (mvpolyPolyMvpolyDef B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have diff_det_eq_of_matrix_lem_6 : G.det = (matrixMatrixDef_4 B : ℂ) := by
    have h1 := det_eq_lem_334 B
    rw [← matrix_linear_eq_lem_10734 B] at h1
    have coeff_ne_zero_of_val_lem : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ coeff_ne_zero_of_val_lem
    rw [h1]; push_cast; ring
  have h_step_hyp_9926 : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← diff_det_eq_of_matrix_lem_6, ← h_step_hyp_9926,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem det_norm_eq_of_matrix_lem_12 {N k : ℕ} (B : Fin k → Space2 N) (M : Matrix (Fin k) (Fin k) ℂ) :
    matrixMatrixDef_4 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * matrixMatrixDef_4 B := by
  have h_eq_hyp_8270 : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold matrixMatrixDef_4
  rw [h_eq_hyp_8270, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem matrix_linear_eq_lem_13666 {N k : ℕ} (y : Space2 N) (hy : y ≠ 0) (V : Fin k → Space2 N) :
    matrixMatrixDef_4 (Fin.cons y V : Fin (k + 1) → Space2 N) =
      matrixNormSumDef y * matrixMatrixDef_4 (fun j => V j - (star y ⬝ᵥ V j / (matrixNormSumDef y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (matrixNormSumDef y : ℂ) with hc
  set W : Fin k → Space2 N := fun j => V j - c j • y with hW
  have hny : (matrixNormSumDef y : ℂ) ≠ 0 := by
    rw [tensor_liouville_eq_lem_412]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have val_fld_5832 : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → Space2 N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := det_norm_eq_of_matrix_lem_12 (Fin.cons y V : Fin (k + 1) → Space2 N) M
  rw [val_fld_5832, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold matrixMatrixDef_4
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← tensor_liouville_eq_lem_412]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← tensor_liouville_eq_lem_412, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem sum_prod_le_lem_30 {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem sum_le_lem_1356 {N k : ℕ} (W : Fin k → Space2 N) :
    matrixMatrixDef_4 W ≤ ((∑ j, matrixNormSumDef (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h_step_hyp_50324 : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (matrixNormSumDef (W j) : ℂ) := by simp [Matrix.trace, hG, tensor_liouville_eq_lem_412]
  have matrix_linear_mem_lem_1702 : ∑ j, matrixNormSumDef (W j) = ∑ i, h_step_hyp_50324.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans h_step_hyp_50324.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have diff_det_eq_of_matrix_lem_6 : matrixMatrixDef_4 W = ∏ i, h_step_hyp_50324.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [h_step_hyp_50324.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [diff_det_eq_of_matrix_lem_6, matrix_linear_mem_lem_1702]
  exact sum_prod_le_lem_30 _ h_step_hyp_50324.eigenvalues_nonneg

private theorem matrix_linear_eq_lem_5306 {N : ℕ} (y : Space2 N) (hy : y ≠ 0) (V : Space2 N) :
    matrixNormSumDef (V - (star y ⬝ᵥ V / (matrixNormSumDef y : ℂ)) • y) = matrixNormSumDef y * matrixNormDef y V := by
  have hn : (matrixNormSumDef y : ℂ) ≠ 0 := by exact_mod_cast (tensor_liouville_lt_lem_26 hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [tensor_liouville_eq_lem_412 (V - _)]
  simp only [matrixNormDef, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← tensor_liouville_eq_lem_412]
  field_simp
  ring

private theorem log_eq_lem_152 (hL : IsMatrixExistsPred148) {N : ℕ} (y : Space2 N) (hy : y ≠ 0) (V : Space2 N) :
    derivDef_60 (fun z => Real.log (matrixNormSumDef z)) y V = matrixNormDef y V := by
  have hpos := tensor_liouville_lt_lem_26 hy
  have h_step_hyp_41780 : ContDiffAt ℝ 2 (matrixNormSumDef : Space2 N → ℝ) y := by
    have : ContDiff ℝ 2 (matrixNormSumDef : Space2 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have diff_on_diff_exists_lem_8 : ContDiffAt ℝ 2 Real.log (matrixNormSumDef y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (Space2 N) Real.log matrixNormSumDef y V h_step_hyp_41780 diff_on_diff_exists_lem_8
  have hd : deriv (deriv Real.log) (matrixNormSumDef y) = -(matrixNormSumDef y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change derivDef_60 (Real.log ∘ matrixNormSumDef) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, matrixNormDef]
  field_simp
  ring

private theorem matrix_linear_eq_zero_lem_152 {N : ℕ} (y V : Space2 N) : 0 ≤ matrixNormDef y V := by
  by_cases hy : y = 0
  · simp [matrixNormDef, hy, matrixNormSumDef]
  have h := matrix_linear_eq_lem_5306 y hy V
  have := polynomial_rings_le_lem_1180 (V - (star y ⬝ᵥ V / (matrixNormSumDef y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (tensor_liouville_lt_lem_26 hy)

private theorem matrix_linear_le_lem_232 {N : ℕ} (y : Space2 N) (hy : y ≠ 0) (V : Space2 N) :
    matrixNormDef y V ≤ matrixNormSumDef V / matrixNormSumDef y := by
  have h := tensor_liouville_lt_lem_26 hy
  rw [matrixNormDef, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, polynomial_rings_le_lem_1180 V]

private theorem matrix_linear_eq_lem_1656 {N : ℕ} (y : Space2 N) (hy : y ≠ 0) (V : Space2 N) (c a : ℂ) (hc : c ≠ 0) :
    matrixNormDef (c • y) (c • V + a • y) = matrixNormDef y V := by
  have hny : (matrixNormSumDef y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tensor_liouville_lt_lem_26 hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [matrixNormDef]
  push_cast
  simp only [tensor_liouville_eq_lem_412, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← tensor_liouville_eq_lem_412] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem matrix_linear_lt_lem_210 : IsCoreArithmeticEqPred1814 := by
  intro hL N k
  refine ⟨fun B => ⟨matrix_linear_eq_lem_10734 B, lin_indep_iff_lem_10 B, det_norm_eq_of_matrix_lem_12 B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨log_eq_lem_152 hL y hy V, matrix_linear_eq_zero_lem_152 y V, matrix_linear_le_lem_232 y hy V,
      fun c a hc => matrix_linear_eq_lem_1656 y hy V c a hc⟩⟩⟩
  have hy0 : 0 < matrixNormSumDef y := tensor_liouville_lt_lem_26 hy
  rw [matrix_linear_eq_lem_13666 y hy V]
  calc matrixNormSumDef y * matrixMatrixDef_4 (fun j => V j - (star y ⬝ᵥ V j / (matrixNormSumDef y : ℂ)) • y)
      ≤ matrixNormSumDef y * ((∑ j, matrixNormSumDef (V j - (star y ⬝ᵥ V j / (matrixNormSumDef y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (sum_le_lem_1356 _) hy0.le
    _ = matrixNormSumDef y ^ (k + 1) * ((∑ j, matrixNormDef y (V j)) / k) ^ k := by
        simp_rw [matrix_linear_eq_lem_5306 y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end Arithmetic2.Hyperbolic
