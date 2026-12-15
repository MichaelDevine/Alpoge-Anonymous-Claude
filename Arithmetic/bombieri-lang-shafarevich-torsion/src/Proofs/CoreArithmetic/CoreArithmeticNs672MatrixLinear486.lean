import Proofs.MatrixLinear.CoreArithmeticNs4000MatrixLinearNs774
import Proofs.MatrixLinear.CoreArithmeticNs4000Term
set_option autoImplicit false

namespace TorsionPoints.P.CoreArithmeticNs672
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000 Sum
section
variable {ι κ μ ι' κ' μ' ι'' h_step_hyp_61990 μ'' R R' : Type} [CommRing R] [CommRing R'] (e : ι ⊕ κ ≃ μ) (e' : ι' ⊕ κ' ≃ μ') (e'' : ι'' ⊕ h_step_hyp_61990 ≃ μ'')
  (A A' : Matrix ι ι' R) (B B' : Matrix κ κ' R)
def matrixLinearDef_486 : Matrix μ μ' R := (fromBlocks A 0 0 B).submatrix e.symm e'.symm
theorem matrix_eq_lem_2328 {f : R → R'} (h : f 0 = 0) : (matrixLinearDef_486 e e' A B).map f = matrixLinearDef_486 e e' (A.map f) (B.map f) := by
  rw [matrixLinearDef_486, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h, Matrix.map_zero _ h, matrixLinearDef_486]
theorem core_arithmetic_eq_lem_16690 : (matrixLinearDef_486 e e' A B)ᵀ = matrixLinearDef_486 e' e Aᵀ Bᵀ := by rw [matrixLinearDef_486, transpose_submatrix, fromBlocks_transpose]; rfl
theorem core_arithmetic_eq_lem_13290 : matrixLinearDef_486 e e' A B + matrixLinearDef_486 e e' A' B' = matrixLinearDef_486 e e' (A + A') (B + B') :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_add A 0 0 B A' 0 0 B').trans (by rw [add_zero, add_zero]))
theorem core_arithmetic_eq_lem_10910 (c : R) : c • matrixLinearDef_486 e e' A B = matrixLinearDef_486 e e' (c • A) (c • B) :=
  congrArg (submatrix · e.symm e'.symm) ((fromBlocks_smul c A 0 0 B).trans (by rw [smul_zero, smul_zero]))
theorem matrix_eq_zero_lem_72 : -matrixLinearDef_486 e e' A B = matrixLinearDef_486 e e' (-A) (-B) := by simpa using core_arithmetic_eq_lem_10910 e e' A B (-1)
theorem matrix_linear_mem_lem_954 : matrixLinearDef_486 e e' (0 : Matrix ι ι' R) 0 = 0 := by simp [matrixLinearDef_486]
theorem matrix_abs_lt_lem_34 {N : R} (a : ∀ i j, N ∣ (A - A') i j) (b : ∀ i j, N ∣ (B - B') i j) (i : μ) (j : μ') : N ∣ (matrixLinearDef_486 e e' A B - matrixLinearDef_486 e e' A' B') i j := by
  rw [Matrix.sub_apply, matrixLinearDef_486, matrixLinearDef_486, submatrix_apply, submatrix_apply]
  rcases e.symm i with i | i <;> rcases e'.symm j with j | j
  exacts [a i j, by simp, by simp, b i j]
variable [Fintype ι'] [Fintype κ'] [Fintype μ']
theorem core_arithmetic_eq_of_matrix_lem_746 (C : Matrix ι' ι'' R) (D : Matrix κ' h_step_hyp_61990 R) : matrixLinearDef_486 e e' A B * matrixLinearDef_486 e' e'' C D = matrixLinearDef_486 e e'' (A * C) (B * D) := by
  simp [matrixLinearDef_486, fromBlocks_multiply]
theorem sum_eq_lem_42 (x y : μ' → R) : x ⬝ᵥ y = x ∘ e' ∘ inl ⬝ᵥ y ∘ e' ∘ inl + x ∘ e' ∘ inr ⬝ᵥ y ∘ e' ∘ inr := (e'.sum_comp _).symm.trans (Fintype.sum_sum_type _)
theorem suppCoeffDef (y : μ' → R) : (matrixLinearDef_486 e e' A B *ᵥ y) ∘ e ∘ inl = A *ᵥ y ∘ e' ∘ inl ∧ (matrixLinearDef_486 e e' A B *ᵥ y) ∘ e ∘ inr = B *ᵥ y ∘ e' ∘ inr := by
  constructor <;> funext i <;> simp [matrixLinearDef_486, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
variable [DecidableEq ι'] [DecidableEq κ'] [DecidableEq μ']
theorem matrix_eq_lem_1240 : matrixLinearDef_486 e' e' (1 : Matrix ι' ι' R) 1 = 1 := by simp [matrixLinearDef_486]
end
variable {g g' G : ℕ} (ε : Fin g ⊕ Fin g' ≃ Fin G) {τ : ArtinGaloisNs1088 g} {τ' : ArtinGaloisNs1088 g'}
def complexAnalyticDef_42 : artinGaloisDef_1040 g ⊕ artinGaloisDef_1040 g' ≃ artinGaloisDef_1040 G := (Equiv.sumSumSumComm _ _ _ _).trans (ε.sumCongr ε)
theorem core_arithmetic_eq_of_matrix_lem_606 {R : Type} [CommRing R] (a b c d : Matrix (Fin g) (Fin g) R) (a' b' c' d' : Matrix (Fin g') (Fin g') R) :
    matrixLinearDef_486 (complexAnalyticDef_42 ε) (complexAnalyticDef_42 ε) (fromBlocks a b c d) (fromBlocks a' b' c' d') = fromBlocks (matrixLinearDef_486 ε ε a a') (matrixLinearDef_486 ε ε b b') (matrixLinearDef_486 ε ε c c') (matrixLinearDef_486 ε ε d d') := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := ε.surjective i <;> obtain ⟨j | j, rfl⟩ := ε.surjective j <;> simp [matrixLinearDef_486, complexAnalyticDef_42]
theorem core_arithmetic_mem_lem_1118 (R : Type) [CommRing R] : J (Fin G) R = matrixLinearDef_486 (complexAnalyticDef_42 ε) (complexAnalyticDef_42 ε) (J (Fin g) R) (J (Fin g') R) := by
  rw [J, J, J, core_arithmetic_eq_of_matrix_lem_606, ← matrix_eq_zero_lem_72, matrix_eq_lem_1240, matrix_linear_mem_lem_954]
variable (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g')
include h h'
theorem sumDef_8 : matrixLinearDef_486 ε ε τ τ' ∈ absDef_314 G := by
  refine ⟨(core_arithmetic_eq_lem_16690 _ _ _ _).trans (by rw [h.1, h'.1]), ?_⟩
  rw [matrix_eq_lem_2328 _ _ _ _ Complex.zero_im]
  refine .of_dotProduct_mulVec_pos ((core_arithmetic_eq_lem_16690 _ _ _ _).trans (congrArg₂ _ h.2.1 h'.2.1)) fun x n => ?_
  rw [sum_eq_lem_42 ε, (suppCoeffDef _ _ _ _ _).1, (suppCoeffDef _ _ _ _ _).2]
  by_cases z : x ∘ ε ∘ inl = 0
  · exact add_pos_of_nonneg_of_pos (h.2.posSemidef.dotProduct_mulVec_nonneg _) (h'.2.dotProduct_mulVec_pos fun z' =>
      n (funext (ε.surjective.forall.2 (Sum.rec (congrFun z) (congrFun z')))))
  · exact add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos z) (h'.2.posSemidef.dotProduct_mulVec_nonneg _)
theorem core_arithmetic_eq_lem_17688 : artinGaloisDef_132 (matrixLinearDef_486 ε ε τ τ') = matrixLinearDef_486 (complexAnalyticDef_42 ε) (complexAnalyticDef_42 ε) (artinGaloisDef_132 τ) (artinGaloisDef_132 τ') := by
  have : (matrixLinearDef_486 ε ε (τ.map Complex.im) (τ'.map Complex.im))⁻¹ = matrixLinearDef_486 ε ε _ _ := inv_eq_right_inv (by
    rw [core_arithmetic_eq_of_matrix_lem_746, mul_nonsing_inv _ h.2.det_pos.ne'.isUnit, mul_nonsing_inv _ h'.2.det_pos.ne'.isUnit, matrix_eq_lem_1240])
  simp only [artinGaloisDef_132, core_arithmetic_eq_of_matrix_lem_606, matrix_eq_lem_2328 _ _ _ _ Complex.zero_im, matrix_eq_lem_2328 _ _ _ _ Complex.zero_re, this, core_arithmetic_eq_of_matrix_lem_746, core_arithmetic_eq_lem_13290, matrix_eq_zero_lem_72]
theorem core_arithmetic_eq_lem_20200 (y : artinGaloisDef_1040 G → ℚ) : mvpolyPolyDef_720 (matrixLinearDef_486 ε ε τ τ') y = mvpolyPolyDef_720 τ (y ∘ complexAnalyticDef_42 ε ∘ inl) * mvpolyPolyDef_720 τ' (y ∘ complexAnalyticDef_42 ε ∘ inr) := by
  rw [sum_eq_lem_1106, sum_eq_lem_1106, sum_eq_lem_1106, artinGaloisDef_1422, artinGaloisDef_1422, artinGaloisDef_1422, tsum_mul_tsum_of_summable_norm (diff_norm_eq_lem_6 h _) (diff_norm_eq_lem_6 h' _),
    ← ((ε.arrowCongr (.refl ℤ)).symm.trans (.sumArrowEquivProdArrow _ _ _)).tsum_eq]
  refine tsum_congr fun n => Eq.trans (congrArg ex ?_) (artin_galois_eq_lem_10166 _ _)
  rw [sum_eq_lem_42 ε, sum_eq_lem_42 ε (_ - _), sum_eq_lem_42 ε (_ ∘ inr), (suppCoeffDef _ _ _ _ _).1, (suppCoeffDef _ _ _ _ _).2, add_div, add_div, add_add_add_comm (_ / 2), add_add_add_comm]
  rfl
omit h h'
theorem core_arithmetic_eq_lem_14220 {σ : ℂ ≃+* ℂ} {u : ℕ → AbelianHeightsNs14 g ℤ} {u' : ℕ → AbelianHeightsNs14 g' ℤ} (m : SchemesCurvesNs244 σ τ τ u) (m' : SchemesCurvesNs244 σ τ' τ' u') :
    SchemesCurvesNs244 σ (matrixLinearDef_486 ε ε τ τ') (matrixLinearDef_486 ε ε τ τ') fun N => matrixLinearDef_486 (complexAnalyticDef_42 ε) (complexAnalyticDef_42 ε) (u N) (u' N) := by
  obtain ⟨⟨c, c0, v⟩, c', h_ne_zero_hyp_170, v'⟩ := And.intro m.val m'.val
  refine ⟨sumDef_8 ε m.src m'.src, sumDef_8 ε m.src m'.src, fun N N' a b => matrix_abs_lt_lem_34 _ _ _ _ _ _ (m.core_arithmetic_ne_zero_lem_468 N N' a b) (m'.core_arithmetic_ne_zero_lem_468 N N' a b), fun N a => (m.mul N a).imp fun k p => ⟨p.1, ?_⟩,
    c * c', mul_ne_zero c0 h_ne_zero_hyp_170, fun N N' a b y => ?_⟩
  · obtain ⟨k', q, r⟩ := m'.mul N a
    rw [core_arithmetic_mem_lem_1118 ε, core_arithmetic_eq_lem_16690, core_arithmetic_eq_of_matrix_lem_746, core_arithmetic_eq_of_matrix_lem_746, core_arithmetic_eq_lem_10910]
    refine matrix_abs_lt_lem_34 _ _ _ _ _ _ p.2 fun i j => ?_
    simpa only [sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_add_sub_cancel] using dvd_add (r i j) (((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (zmod_eq_lem_1032 a (p.1.symm.trans q))).mul_right (J (Fin g') ℤ i j))
  · rw [core_arithmetic_eq_lem_20200 ε m.src m'.src, core_arithmetic_eq_lem_20200 ε m.src m'.src, map_mul, mul_mul_mul_comm]
    exact congrArg₂ _ ((v N N' a b (y ∘ complexAnalyticDef_42 ε ∘ inl)).trans (by rw [← (suppCoeffDef (complexAnalyticDef_42 ε) _ _ (u' N') y).1]; rfl)) ((v' N N' a b (y ∘ complexAnalyticDef_42 ε ∘ inr)).trans (by rw [← (suppCoeffDef (complexAnalyticDef_42 ε) _ (u N') _ y).2]; rfl))
end TorsionPoints.P.CoreArithmeticNs672
