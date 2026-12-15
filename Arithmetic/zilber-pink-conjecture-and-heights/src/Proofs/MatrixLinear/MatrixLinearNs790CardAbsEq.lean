import Proofs.MatrixLinear.ZMatrixCardAbs
import Proofs.ArtinGalois.MatrixLinearNs790LogExistsPred26
import Proofs.MatrixLinear.MatrixLinearNs790CardAbsLe
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinearNs98
import Proofs.MatrixLinear.MatrixLinearNs790MatrixEq1104

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem card_abs_eq_lem_16 : SubmoduleMatrixCardStruct4 := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), fun E J W X matrix_linear_eq_of_mvpoly_poly_lem_274 hE matrix_eq_zero_lem_168 r st => ?_⟩
  clear hκ hR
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

theorem matrix_linear_eq_lem_6758 (P : SubmoduleMatrixCardStruct16) (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) : MatrixCardAbsStruct := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, mvpoly_poly_eq_lem_1986, P⟩ := P (ι × ι) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_130 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at mvpoly_poly_eq_lem_1986
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR (by have := CoreArithmeticNs1418.up (k := 3) mvpoly_poly_eq_lem_1986; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 hκ; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), ?_⟩
  clear mvpoly_poly_eq_lem_1986 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 env MatrixLinearNs996 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have val_fld_3528 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_step_hyp_40694⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => polynomialRingsDef_562 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.1 T
    have ne : polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (polynomialRingsDef_562 (2 • 1)) W T' ((combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨polynomialRingsDef_562 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N MatrixLinearNs996 => by
        obtain ⟨u, matrix_linear_eq_lem_2250, hu⟩ := G σ hσ N MatrixLinearNs996
        refine ⟨_, (combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.2.2 N σ u matrix_linear_eq_lem_2250, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((matrix_eq_lem_242 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) →
        Dual (IsMvpolyPolyCardExistsPred10 E) (𝒪.map φ) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = polynomialRingsDef_562 (2 • a) from rfl, matrix_eq_lem_2726, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.matrix_linear_eq_of_mvpoly_poly_lem_274.pos (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_card_le_of_abs_lem combinatorics_graph_eq_lem_3330 hE matrix_eq_zero_lem_168
      have polynomial_rings_not_lem_24 := matrix_card_abs_le_lem_4 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize matrixNormSumDef (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 MatrixLinearNs766, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) val_fld_3528, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem matrix_linear_eq_lem_10460 (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) (r1 : ArtinGaloisNs1956) : MatrixCardAbsStruct4 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, mvpoly_poly_eq_lem_1986, e1⟩ := card_abs_eq_lem_16 (ι × ι) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_130 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at mvpoly_poly_eq_lem_1986
  refine ⟨c, CoreArithmeticNs1418.up mvpoly_poly_eq_lem_1986, fun E J X C matrix_linear_eq_of_mvpoly_poly_lem_274 hE MatrixLinearNs766 matrix_eq_zero_lem_168 env => ?_⟩
  obtain ⟨W, ⟨⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩, -⟩, h_step_hyp_40694⟩ := env.least
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := e1 _ _ W X ((combinatorics_graph_eq_lem_3330 ι E J 0).2.1 matrix_linear_eq_of_mvpoly_poly_lem_274) ((combinatorics_graph_eq_lem_3330 ι E J 0).2.2.1 hE) (fun p q => by
    rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_apply]
    split_ifs
    exacts [matrix_eq_zero_lem_168 _ _, abs_zero.trans_le MatrixLinearNs766]) abelianHeightsDef_260 complexAnalyticDef_38
  obtain ⟨e, Q, e0, hQ⟩ := core_arithmetic_exists_lem_770 P
  have fix : ∀ x ∈ C, MatrixLinearNs98 P x = x := fun x hx => matrix_eq_lem_520 (Matrix.ext fun i j =>
    congrFun ((matrix_eq_lem_1184 P x).trans (p2 _ ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • MatrixLinearNs98 P (matrixMatrixDef_106 z) = matrixMatrixDef_106 (MatrixLinearNs98 Q z) := fun z => by rw [matrix_eq_lem_1994, ← hQ, artin_galois_eq_of_mvpoly_poly_lem_38]
  refine ⟨MatrixLinearNs98 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_step_hyp_40694 _).1 (matrix_eq_lem_1184 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := core_arithmetic_ne_zero_lem_70 (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 x)) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 y))
    rw [← matrix_eq_lem_1184, ← matrix_eq_lem_1184, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330] at this
    exact_mod_cast this
  · convert core_arithmetic_iff_lem_736 (a, b) (i, j)
    simp [MatrixLinearNs98, polynomialRingsDef_562, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : IsMvpolyPolyCardExistsPred10 J * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) * IsMvpolyPolyCardExistsPred10 J := by
      have : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) = (e : ℝ) • submoduleMatrixMatrixDef_2 P := by
        rw [← hQ]
        ext p q
        simp [submoduleMatrixMatrixDef_2]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show IsMvpolyPolyCardExistsPred10 J * submoduleMatrixMatrixDef_2 P = _ from matrix_linear_le_lem_512]
    have witt_subspace_eq_lem_336 : MatrixLinearNs98 Q 1 = (e : ℤ) • 1 := matrix_eq_lem_362 (by rw [← int, matrix_eq_lem_2158, matrix_eq_lem_350, fix 1 C.one_mem, Int.cast_natCast])
    have val_iff_lem_160 : ∀ i j, (e : ℤ) * N ∣ (MatrixLinearNs98 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * matrixLinearDef_486 Q j l) i l := by
        rw [show (e : ℤ) • u = u * MatrixLinearNs98 Q 1 by rw [witt_subspace_eq_lem_336, Matrix.mul_smul, mul_one], mul_apply]
        simp only [sum_eq_of_matrix_lem_248, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, sum_eq_of_matrix_lem_248, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (matrixLinearDef_486 Q j l) (matrix_linear_eq_of_matrix_lem_542 c1 j l) i l)
    choose m hm using val_iff_lem_160
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrix_eq_lem_2158]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem matrix_linear_eq_lem_7108 (c0 : CoreArithmeticNs100) (matrix_linear_mem_lem_1776 : SubmoduleMatrixCardStruct12) (matrix_linear_ne_zero_lem_38 : SubmoduleMatrixCardStruct14) (idealNormIdealDiscrDef_2 : CoreArithmeticNs1418.MatrixDetCoprimeStruct2) (e2 : EuclideanPlaneR2) (matrix_linear_eq_lem_9940 : MatrixCardAbsStruct) (matrix_linear_eq_lem_662 : MatrixCardAbsStruct4) : MatrixCardAbsStruct2 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, h_le_hyp_11092, matrix_linear_mem_lem_1776⟩ := matrix_linear_mem_lem_1776 ι R₀ hR hκ
  obtain ⟨a2, h_le_hyp_1686, matrix_linear_ne_zero_lem_38⟩ := matrix_linear_ne_zero_lem_38 ι R₀ hR hκ
  obtain ⟨c, h_ne_zero_hyp_1158, idealNormIdealDiscrDef_2⟩ := idealNormIdealDiscrDef_2 ι R₀ hR hκ
  obtain ⟨a3, h_card_le_hyp_254, matrix_linear_eq_lem_9940⟩ := matrix_linear_eq_lem_9940 ι R₀ hR hκ
  obtain ⟨polynomial_rings_le_lem_1128, h_finrank_hyp_72, matrix_linear_eq_lem_662⟩ := matrix_linear_eq_lem_662 ι R₀ hR hκ
  refine ⟨(a3 + polynomial_rings_le_lem_1128 + 2) * a2 + (c.factorial + (a3 + (a3 + polynomial_rings_le_lem_1128 + 2) * a1)) * c, CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR (by have := CoreArithmeticNs1418.up (k := 4) h_ne_zero_hyp_1158; have := CoreArithmeticNs1418.up (k := 4) h_le_hyp_11092; have := CoreArithmeticNs1418.up (k := 4) h_le_hyp_1686; have := CoreArithmeticNs1418.up (k := 4) h_finrank_hyp_72; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), ?_⟩
  clear h_ne_zero_hyp_1158 h_le_hyp_11092 h_le_hyp_1686 h_card_le_hyp_254 h_finrank_hyp_72 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 pf mt deriv_norm_integral_le_lem_2 G
  obtain ⟨C, env⟩ := e2 ι E J T.matrix_linear_eq_of_mvpoly_poly_lem_274
  obtain ⟨pr, e, e0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816⟩ := matrix_linear_eq_lem_662 E J X C T.matrix_linear_eq_of_mvpoly_poly_lem_274 hE MatrixLinearNs766 matrix_eq_zero_lem_168 env
  have q0 := deriv_norm_integral_le_lem_2.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    IsMatrixMatrixExistsPred4 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ IsMatrixMatrixEqPred6 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := matrix_linear_eq_lem_9940 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N MatrixLinearNs996 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, matrix_linear_eq_lem_2250, u1, core_arithmetic_eq_lem_20322⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.matrix_linear_eq_of_mvpoly_poly_lem_274.threeSiteGhzOrWittVar matrix_linear_eq_lem_2250).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N MatrixLinearNs996).1 _ p matrix_linear_eq_lem_2250, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (core_arithmetic_eq_lem_15176 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 core_arithmetic_eq_lem_15176
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => matrix_linear_prop_of_matrix_lem_262 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := core_arithmetic_eq_lem_20322 y hy
        exact ⟨z, hz, matrix_linear_prop_of_matrix_lem_262 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • matrixMatrixDef_106 l))ᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z := fun l r coreArithmeticDef_224 hl => matrix_linear_eq_of_matrix_lem_1272 fun a ha => by
    have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos coreArithmeticDef_224 q0).ne'
    have h_dvd_hyp_68 : (r : ℤ) ∣ q := by exact_mod_cast coreArithmeticDef_224
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (matrixMatrixDef_106 a) = matrixMatrixDef_106 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := val_fld_2816 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_dvd_hyp_68.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := val_fld_5106 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, matrix_eq_lem_2158, matrix_eq_lem_2158, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_dvd_hyp_68.mul_right _
    refine ⟨z, ?_⟩
    rw [abelian_heights_eq_lem_2914, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (matrixMatrixDef_106 l)ᵀ = matrixMatrixDef_106 lᵀ from rfl,
      ← matrix_eq_lem_1324, ← matrix_eq_lem_1324, matrix_eq_lem_2728, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (matrixMatrixDef_106 x * pr (matrixMatrixDef_106 y)).trace = r * z := fun x r coreArithmeticDef_224 hx y => by
    have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos coreArithmeticDef_224 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r coreArithmeticDef_224 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [abelian_heights_eq_lem_2914, log_sum_prod_exists_lem _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (matrixMatrixDef_106 (-(x * E))ᵀ)ᵀ = matrixMatrixDef_106 (-(x * E))ᵀᵀ from rfl, ← matrix_eq_lem_1324, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have val_fld_3528 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have mvpolyPolyIdealDef_20 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 mvpolyPolyIdealDef_20 hδ ⊢
  have IsCoreArithmeticEqPred2394 := artin_galois_prop_of_matrix_det_lem_2 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + polynomial_rings_le_lem_1128)) δ0 m1 log_sum_prod_exists_lem (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((val_fld_1812 i j a b).trans (pow_le_pow_left₀ (by linarith) mvpolyPolyIdealDef_20 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [submodule_matrix_lt_lem_2, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have polynomial_rings_eq_lem_6492 : ∀ n, (p ^ (a3 + polynomial_rings_le_lem_1128) + 2) ^ n ≤ p ^ ((a3 + polynomial_rings_le_lem_1128 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + polynomial_rings_le_lem_1128) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, discrDef_14, hN⟩ := (matrix_linear_mem_lem_1776 _ _ (by positivity) IsCoreArithmeticEqPred2394).2 env.nd
  have MatrixLinearNs996 := discrDef_14.1
  refine ⟨(matrix_linear_ne_zero_lem_38 _ (by positivity)).1 _ _ ((polynomial_rings_eq_lem_6492 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, matrix_prop_of_submodule_lem_4 (U := 𝔫.toSubmodule) deriv_norm_integral_le_lem_2 (by positivity)
      (idealNormIdealDiscrDef_2 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r coreArithmeticDef_224 x hx h i j => ?_), ?_⟩
  · rw [env.cen]
    exact ((matrix_linear_ne_zero_lem_38 _ (by positivity)).2.2 _ ⊥ IsCoreArithmeticEqPred2394 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := discrDef_14.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r coreArithmeticDef_224 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, submodule_matrix_lt_lem_2, trace_single_mul, sub_eq_zero] at this
    rw [log_sum_prod_exists_lem _ hB, trace_mul_comm, ← this] at hz
    simp only [matrixMatrixDef_106, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (matrix_card_abs_le_lem_4 p2 _) (mul_le_mul hδ (hN.trans (polynomial_rings_eq_lem_6492 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end MatrixLinearNs790
