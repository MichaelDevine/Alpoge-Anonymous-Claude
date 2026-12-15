import Proofs.MatrixLinear.MatrixLinearNs790Matrix170

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev core_arithmetic_eq_lem_154 {R : Type} (x : ι × ι → R) (j : ι) : ι → R := fun i => x (i, j)

theorem matrix_sum_eq_lem_50 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × ι → R) (j : ι) : core_arithmetic_eq_lem_154 (IsMvpolyPolyCardExistsPred10 A *ᵥ x) j = A *ᵥ core_arithmetic_eq_lem_154 x j := by
  ext i
  simp [IsMvpolyPolyCardExistsPred10, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

theorem sum_eq_of_matrix_lem_228 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) : artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 E) x y = ∑ j, artinGaloisDef_26 E (core_arithmetic_eq_lem_154 x j) (core_arithmetic_eq_lem_154 y j) := by
  have : (IsMvpolyPolyCardExistsPred10 E).map (Int.cast : ℤ → ℝ) = IsMvpolyPolyCardExistsPred10 (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [artinGaloisDef_26, this, ← matrix_sum_eq_lem_50, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sum_eq_of_matrix_lem_94 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι × ι → ℝ) :
    matrixNormSumDef (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) x = ∑ j, matrixNormSumDef E J (core_arithmetic_eq_lem_154 x j) := by simp only [matrixNormSumDef, sum_eq_of_matrix_lem_228, matrix_sum_eq_lem_50]

theorem prod_eq_of_matrix_lem_6 (E : Matrix ι ι ℤ) (x y : ι × ι → ℝ) :
    complexAnalyticDef_42 (artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 E) x y / 2) = ∏ j, complexAnalyticDef_42 (artinGaloisDef_26 E (core_arithmetic_eq_lem_154 x j) (core_arithmetic_eq_lem_154 y j) / 2) := by
  simp only [complexAnalyticDef_42, sum_eq_of_matrix_lem_228, Finset.sum_div, ofReal_sum, Finset.mul_sum, exp_sum]

theorem prod_eq_of_matrix_lem_2 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (y p : ι × ι → ℝ) :
    SchemesCurvesNs116 (IsMvpolyPolyCardExistsPred10 E) y (tensorPower θ) p = ∏ j, SchemesCurvesNs116 E (core_arithmetic_eq_lem_154 y j) θ (core_arithmetic_eq_lem_154 p j) := by
  simp only [SchemesCurvesNs116, prod_eq_of_matrix_lem_6, Finset.prod_mul_distrib]
  rfl

theorem matrix_eq_lem_432 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : IsMvpolyPolyCardExistsPred10 A * IsMvpolyPolyCardExistsPred10 A = -1 := by
  rw [IsMvpolyPolyCardExistsPred10, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)

theorem combinatorics_graph_prop_of_matrix_lem_18 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : MatrixLinearNs2040 E J) : MatrixLinearNs2040 (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) where
  mvpolyPolySumDef_28 := by
    rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.mvpolyPolySumDef_28)
  threeSiteGhzOrWittVar := by
    rw [IsMvpolyPolyCardExistsPred10, det_blockDiagonal, Finset.prod_const]
    exact h.threeSiteGhzOrWittVar.pow _
  sq := matrix_eq_lem_432 h.sq
  sym x y := by simp only [sum_eq_of_matrix_lem_228, matrix_sum_eq_lem_50, h.sym (core_arithmetic_eq_lem_154 x _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    rw [sum_eq_of_matrix_lem_94]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (core_arithmetic_eq_lem_154 x l) 0
    exacts [by simp [e, matrixNormSumDef, artinGaloisDef_26], (h.pos _ e).le]

omit [DecidableEq ι] in
theorem exp_card_norm_le_lem_6 {f : ι → ℂ} {η : ℝ} (h : ∀ j, ‖f j‖ ≤ Real.exp η) :
    ‖∏ j, f j‖ ≤ Real.exp (Fintype.card ι * η) := by
  rw [norm_prod, Real.exp_nat_mul, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

theorem diff_eq_of_matrix_lem_34 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} (T : CoreArithmeticNs1748 E J θ) : CoreArithmeticNs1748 (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) (tensorPower θ) := by
  refine ⟨combinatorics_graph_prop_of_matrix_lem_18 T.matrix_linear_eq_of_mvpoly_poly_lem_274, ⟨continuous_finset_prod _ fun j _ => T.artin_galois_prop_lem_1672.cont.comp (by fun_prop), fun q w => ?_⟩,
    fun a => ?_, fun x => Finset.prod_congr rfl fun j _ => T.even (core_arithmetic_eq_lem_154 x j), fun h => T.ne (funext fun x => ?_)⟩
  · convert Differentiable.fun_finset_prod (u := Finset.univ) fun j _ => T.artin_galois_prop_lem_1672.artinGaloisDef_934 (core_arithmetic_eq_lem_154 q j) (core_arithmetic_eq_lem_154 w j) using 2 with t
    rw [prod_eq_of_matrix_lem_2, sum_eq_of_matrix_lem_94, Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_div, ofReal_sum, exp_sum]
    simp only [core_arithmetic_le_lem, ← matrix_sum_eq_lem_50]
    rfl
  · have : ∀ j, ∃ s : ℂ, s ^ 2 = 1 ∧ SchemesCurvesNs116 E (core_arithmetic_eq_lem_154 (artinGaloisDef_98 a) j) θ = s • θ := fun j =>
      (T.convex_measure_exists_lem_240 (core_arithmetic_eq_lem_154 a j)).elim (fun h => ⟨1, by simp, h.trans (by simp)⟩) fun h => ⟨-1, by simp, h.trans (by simp)⟩
    choose s s1 hs using this
    have e : SchemesCurvesNs116 (IsMvpolyPolyCardExistsPred10 E) (artinGaloisDef_98 a) (tensorPower θ) = (∏ j, s j) • tensorPower θ := funext fun p => by
      simp only [prod_eq_of_matrix_lem_2, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
      rfl
    rw [e]
    exact (sq_eq_one_iff.1 (by simp [← Finset.prod_pow, s1] : (∏ j, s j) ^ 2 = 1)).imp
      (by rw [·, one_smul]) (by rw [·, neg_one_smul])
  · obtain ⟨j, -, h⟩ := Finset.prod_eq_zero_iff.1 (congrFun h fun p => x p.1)
    exact h

theorem combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312 := by
  refine fun ι _ _ E J θ => ⟨fun x y => ⟨?_, matrix_eq_lem_242 x y⟩, combinatorics_graph_prop_of_matrix_lem_18, fun h => ⟨matrix_eq_lem_432 h.1, fun p q => ?_⟩, diff_eq_of_matrix_lem_34,
    fun k η D => ⟨mul_nonneg (Nat.cast_nonneg _) D.nonneg, fun N a MatrixLinearNs996 => .prod _ fun j _ => D.int N (core_arithmetic_eq_lem_154 a j) MatrixLinearNs996,
      fun σ N a MatrixLinearNs996 => ?_, fun x => exp_card_norm_le_lem_6 fun j => D.sup _, fun a => prod_mem fun j _ => D.mem (core_arithmetic_eq_lem_154 a j),
      D.ne.elim fun a h => ⟨fun p => a p.1, Finset.prod_ne_zero_iff.2 fun _ _ => h⟩⟩,
    fun N σ u ⟨⟨κ, e, h⟩, h'⟩ => ⟨⟨∏ _j : ι, κ, fun p => e p.1, fun a => ?_⟩, fun a b => ?_⟩⟩
  · rw [sum_eq_of_matrix_lem_228, Matrix.mul_assoc]
    simp [artinGaloisDef_26, Matrix.trace, mul_apply, dotProduct, mulVec, polynomialRingsDef_562, submoduleMatrixMatrixDef_2, matrixMatrixDef_106]
  · rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_apply]
    split_ifs
    exacts [h.2 _ _, by simp]
  · rw [tensorPower, map_prod]
    exact exp_card_norm_le_lem_6 fun j => D.conj σ N (core_arithmetic_eq_lem_154 a j) MatrixLinearNs996
  · rw [tensorPower, map_prod, prod_eq_of_matrix_lem_2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (h (core_arithmetic_eq_lem_154 a j)).trans (by rw [← matrix_sum_eq_lem_50]; rfl)
  · rw [prod_eq_of_matrix_lem_6, prod_eq_of_matrix_lem_6, map_prod]
    exact Finset.prod_congr rfl fun j _ => (h' (core_arithmetic_eq_lem_154 a j) (core_arithmetic_eq_lem_154 b j)).trans (by rw [← matrix_sum_eq_lem_50, ← matrix_sum_eq_lem_50]; rfl)

end MatrixLinearNs790
