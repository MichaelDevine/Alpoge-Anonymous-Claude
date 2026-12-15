import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinearLt

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem card_abs_le_of_matrix_lem_22 {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A * B) i j| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ((abs_nonneg _).trans (hA i l)))).trans_eq (by simp))

theorem abs_le_of_matrix_lem {A : Matrix ι ι ℝ} (h : A.PosSemidef) {a : ℝ} (ha : ∀ i, A i i ≤ a) (i j : ι) : |A i j| ≤ a := by
  have s : A j i = A i j := h.1.apply i j
  have p := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul] at p q
  rw [abs_le]
  constructor <;> linarith [ha i, ha j]

theorem matrix_eq_zero_of_submodule_lem {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {W : Submodule ℝ (ι → ℝ)} (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2040 E J) (r : IsRat W)
    (st : ∀ x ∈ W, J *ᵥ x ∈ W) : ∃ P : Matrix ι ι ℚ, (∀ x, submoduleMatrixMatrixDef_2 P *ᵥ x ∈ W) ∧ ∀ w ∈ W, ∀ x, artinGaloisDef_26 E w (x - submoduleMatrixMatrixDef_2 P *ᵥ x) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (ι → ℚ), ∀ x, x ∈ U ↔ (fun i => (x i : ℝ)) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft ι), fun _ => Iff.rfl⟩
  have o : ∀ v ∈ LinearMap.BilinForm.orthogonal (toBilin' (matrixMatrixDef_106 E)) U, ∀ w ∈ W, artinGaloisDef_26 E w (fun i => (v i : ℝ)) = 0 := by
    refine fun v core_arithmetic_eq_lem_15176 w hw => (Submodule.span_le (p := LinearMap.ker
      ((toBilin' (E.map (Int.cast : ℤ → ℝ))).flip fun i => (v i : ℝ)))).2 ?_ (r hw) |> (toBilin'_apply' _ _ _).symm.trans
    rintro _ ⟨h, a, rfl⟩
    have : toBilin' (matrixMatrixDef_106 E) _ v = 0 := core_arithmetic_eq_lem_15176 (fun i => a i) ((hU _).2 (by simp only [Rat.cast_intCast]; exact h))
    change toBilin' _ _ _ = 0
    simp only [toBilin'_apply, matrixMatrixDef_106, artinGaloisDef_98, map_apply] at this ⊢
    exact_mod_cast this
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (matrixMatrixDef_106 E)) (W := U) fun x y h => by
      rw [toBilin'_apply'] at h ⊢
      rw [dotProduct_mulVec, ← mulVec_transpose, show (matrixMatrixDef_106 E)ᵀ = matrixMatrixDef_106 Eᵀ from rfl, matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28, matrix_eq_lem_896, neg_mulVec,
        dotProduct_comm, dotProduct_neg, h, neg_zero]).2 (Submodule.disjoint_def.2 fun x hx h => by
      by_contra x0
      exact (matrix_linear_eq_of_mvpoly_poly_lem_274.pos _ fun e => x0 (funext fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun e i))).ne'
        (o x h _ (st _ ((hU x).1 hx))))
  choose u hu v core_arithmetic_eq_lem_15176 e using fun j => Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := Pi.single j 1)))
  have m : ∀ (u : ι → ι → ℚ) x, submoduleMatrixMatrixDef_2 (of u)ᵀ *ᵥ x = ∑ j, x j • fun i => (u j i : ℝ) := fun u x => by
    ext i
    simp [submoduleMatrixMatrixDef_2, mulVec, dotProduct, mul_comm]
  refine ⟨(of u)ᵀ, fun x => m u x ▸ W.sum_mem fun j _ => W.smul_mem _ ((hU _).1 (hu j)), fun w hw x => ?_⟩
  have : (of u)ᵀ + (of v)ᵀ = 1 := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp [one_apply, Pi.single_apply])
  rw [show x - submoduleMatrixMatrixDef_2 (of u)ᵀ *ᵥ x = submoduleMatrixMatrixDef_2 (of v)ᵀ *ᵥ x by
    rw [sub_eq_iff_eq_add', ← add_mulVec, ← show submoduleMatrixMatrixDef_2 _ = submoduleMatrixMatrixDef_2 _ + submoduleMatrixMatrixDef_2 _ from map_add matrixDef_730 _ _, this,
      show submoduleMatrixMatrixDef_2 1 = 1 from map_one matrixDef_730, one_mulVec], m, artinGaloisDef_26, mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVec_smul, dotProduct_smul, ← artinGaloisDef_26, o _ (core_arithmetic_eq_lem_15176 j) w hw, smul_zero]

theorem abelian_heights_eq_lem_14 : CoreArithmeticNs3744 := by
  refine fun ι _ _ => ⟨Fintype.card ι ^ 3 + 2, fun E J W X matrix_linear_eq_of_mvpoly_poly_lem_274 hE matrix_eq_zero_lem_168 r st => ?_⟩
  obtain ⟨P, p1, p2⟩ := matrix_eq_zero_of_submodule_lem matrix_linear_eq_of_mvpoly_poly_lem_274 r st
  obtain ⟨f1, f2⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274.sum_eq_lem_32
  have fix : ∀ x ∈ W, submoduleMatrixMatrixDef_2 P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (matrix_linear_eq_of_mvpoly_poly_lem_274.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, artinGaloisDef_26 E x y = x ⬝ᵥ submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) *ᵥ y := fun x y => by
    rw [artinGaloisDef_26]
    congr 2
  have sk : (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E))ᵀ = -submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) := (congrArg (fun x => submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x)) matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28).trans (map_neg (matrixDef_730.comp matrixDef_170) E)
  have sq : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) = -1 := by
    rw [← matrix_eq_lem_2850, ← matrix_eq_lem_1324, hE.1]
    exact (map_neg (matrixDef_730.comp matrixDef_170) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) i j| ≤ 1 := fun i j => by
    simp only [submoduleMatrixMatrixDef_2, matrixMatrixDef_106, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * submoduleMatrixMatrixDef_2 P = submoduleMatrixMatrixDef_2 P * J ∧ ∀ i j, |submoduleMatrixMatrixDef_2 P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E) = e at *
  generalize submoduleMatrixMatrixDef_2 P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have polynomial_rings_le_lem_1128 : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], polynomial_rings_le_lem_1128, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have polynomial_rings_le_lem_1056 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← polynomial_rings_le_lem_1128, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [polynomial_rings_le_lem_1056, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, polynomial_rings_le_lem_1056, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := card_abs_le_of_matrix_lem_22 (card_abs_le_of_matrix_lem_22 matrix_eq_zero_lem_168 b) (abs_le_of_matrix_lem s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (card_abs_le_of_matrix_lem_22 b matrix_eq_zero_lem_168 l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, matrix_linear_eq_of_mvpoly_poly_lem_274.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have MatrixLinearNs766 := (abs_nonneg _).trans (matrix_eq_zero_lem_168 i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (matrix_card_abs_le_lem_4 (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

end MatrixLinearNs790
