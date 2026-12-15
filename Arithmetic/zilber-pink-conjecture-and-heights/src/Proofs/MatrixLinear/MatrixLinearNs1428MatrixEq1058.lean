import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428Matrix206
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem matrix_eq_lem_1058 (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrix_eq_lem_2402 (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (submoduleMatrixMatrixDef_2 A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, submoduleMatrixMatrixDef_2, matrix_eq_lem_1058]
theorem matrix_eq_lem_258 (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * submoduleMatrixMatrixDef_2 A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, submoduleMatrixMatrixDef_2, mul_comm (y _ _), matrix_eq_lem_1058, mul_comm (l _)]
theorem matrix_eq_lem_2850 (A : Matrix k m ℚ) (B : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 (A * B) = submoduleMatrixMatrixDef_2 A * submoduleMatrixMatrixDef_2 B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_linear_eq_of_matrix_lem_412 [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((submoduleMatrixMatrixDef_2 (μ.map l))ᵀ * submoduleMatrixMatrixDef_2 A).trace = l (μᵀ * submoduleMatrixMatrixDef_2 A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (submoduleMatrixMatrixDef_2 Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, submoduleMatrixMatrixDef_2]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, matrix_eq_lem_258, ← h1, matrix_eq_lem_2850]
  rfl
theorem matrix_sum_eq_lem_104 [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (submoduleMatrixMatrixDef_2 x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem matrix_eq_lem_2982 (l : ℝ →ₗ[ℚ] ℚ) (b : MatrixLinearNs2262 g r ℚ) (y : MatrixLinearNs2262 g r ℝ) : (matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) y).map l = matrixLinearDef_962 b (y.map l) := by
  have matrix_eq_zero_lem_168 : Matrix.J (Fin g) ℝ = submoduleMatrixMatrixDef_2 (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [submoduleMatrixMatrixDef_2, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [matrixLinearDef_962, Matrix.map_sub _ (map_sub l), matrix_eq_zero_lem_168, matrix_eq_lem_258, matrix_eq_lem_258, show (submoduleMatrixMatrixDef_2 b)ᵀ = submoduleMatrixMatrixDef_2 bᵀ from rfl, ← matrix_eq_lem_2850, matrix_eq_lem_2402]
  rfl
theorem matrix_card_abs_le_lem_8 {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : (matrixLinearDef_962 x y)ᵀ = matrixLinearDef_962 x y := by
  simp only [matrixLinearDef_962, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem matrix_linear_eq_lem_7654 : IsMatrixLinearEqPred516 := by
  intro mean matrix_linear_le_lem_1930 coreArithmeticDef_224 schemesCurvesDef_50 artin_galois_prop_lem_1672 G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => submodule_matrix_mem_lem_38 (W.mem γ)
  let N : Submodule ℝ (MatrixLinearNs1734 r ℝ) := Submodule.span ℝ {A | (∃ x ∈ submoduleMatrixSubmoduleDef ℝ B, ∃ x' ∈ submoduleMatrixSubmoduleDef ℝ B, A = matrixLinearDef_962 x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • matrixLinearDef_962 (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ x' ∈ submoduleMatrixSubmoduleDef ℝ B, matrixLinearDef_962 x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have polynomial_rings_not_lem_24 : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • matrixLinearDef_962 (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have h_mem_hyp_3370 : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact matrix_card_abs_le_lem_8 x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (matrix_card_abs_le_lem_8 _ _) _)
  have convexMeasureDef_106 : ∀ γ, submoduleMatrixMatrixDef_2 (X.c γ) + matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (complexAnalyticDef_36 γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • matrixLinearDef_962 (X.v (complexAnalyticDef_36 γ.1 p0.2.1) - _) y ∈ N :=
      (polynomial_rings_not_lem_24 _ (hc.schemes_curves_eq_lem_248 γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := matrix_linear_mem_of_submodule_lem_204 W.artin_galois_exists_of_submodule_lem γ _ (W.pt p0 hp0).1
    have h5 : matrixLinearDef_962 (complexAnalyticDef_30 ℝ (X.π γ) * X.v p0.2.1) y = matrixLinearDef_962 (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, core_arithmetic_eq_of_det_lem_22]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [core_arithmetic_eq_lem_25068, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : MatrixLinearNs1734 r ℝ →ₗ[ℝ] ℝ) (μ : MatrixLinearNs2262 g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (submoduleMatrixMatrixDef_2 (matrixLinearDef_962 x x')) = 0) →
      (∀ γ, l (submoduleMatrixMatrixDef_2 (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := matrix_sum_eq_lem_104 μ
    have h3 : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ x' ∈ submoduleMatrixSubmoduleDef ℝ B, l (matrixLinearDef_962 x x') = 0 := fun x hx =>
      matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ (l ∘ₗ matrixDef_206 ℝ x) fun x' hx' => matrix_linear_mem_of_submodule_matrix_lem_4 ⊥ (l ∘ₗ (matrixDef_206 ℝ).flip (submoduleMatrixMatrixDef_2 x'))
        (fun z hz => (congrArg l (matrix_eq_lem_2512 z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := artin_galois_prop_lem_1672 G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (matrixDef_206 ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (coreArithmeticDef_224 _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (submoduleMatrixMatrixDef_2 (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (matrixDef_206 ℝ).flip y).restrictScalars ℚ ∘ₗ matrixDef_30 _ _))
    (fun x hx x' hx' => (matrix_linear_eq_of_matrix_lem_412 l μ _).trans (by
      rw [matrix_eq_lem_2512, hμ _ (n1 _ (submodule_matrix_mem_lem_38 hx) _ (submodule_matrix_mem_lem_38 hx')), map_zero, Rat.cast_zero]))
    fun γ => (matrix_linear_eq_of_matrix_lem_412 l μ _).trans (congrArg _ (by
      have := hμ _ (convexMeasureDef_106 γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨convexMeasureDef_642, h_ne_zero_hyp_608⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have polynomial_rings_eq_lem_1442 : ∀ A : MatrixLinearNs1734 r ℚ, (submoduleMatrixMatrixDef_2 A).map convexMeasureDef_642 = A := fun A => by
    ext i j
    have := matrix_eq_lem_1058 convexMeasureDef_642 (A i j) 1
    rwa [mul_one, h_ne_zero_hyp_608, mul_one] at this
  have hmem : ∀ A ∈ N, A.map convexMeasureDef_642 ∈ L := fun A hA => ((coreArithmeticDef_224 _ _).1 L A).1 (hL ▸ hA) convexMeasureDef_642
  have mvpoly_poly_submodule_exists_lem_6 : ∀ γ : IsMultiplicativeSpectrumPoint g, submoduleMatrixMatrixDef_2 (complexAnalyticDef_30 ℚ γ) = complexAnalyticDef_30 ℝ γ := fun γ => by
    ext i j
    simp [submoduleMatrixMatrixDef_2, complexAnalyticDef_30]
  have core_arithmetic_eq_lem_15176 : ∀ γ, complexAnalyticDef_30 ℚ (X.π γ) * y.map convexMeasureDef_642 = y.map convexMeasureDef_642 := fun γ => by rw [← matrix_eq_lem_2402, mvpoly_poly_submodule_exists_lem_6, W.inv]
  have polynomial_rings_le_lem_1608 : ∀ γ, X.c γ + matrixLinearDef_962 (X.b γ) (y.map convexMeasureDef_642) ∈ L := fun γ => by
    have := hmem _ (convexMeasureDef_106 γ)
    rwa [Matrix.map_add _ (map_add convexMeasureDef_642), polynomial_rings_eq_lem_1442, matrix_eq_lem_2982] at this
  generalize y.map convexMeasureDef_642 = v₁ at core_arithmetic_eq_lem_15176 polynomial_rings_le_lem_1608
  have polynomial_rings_le_lem_1756 : ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, matrixLinearDef_962 x (y - submoduleMatrixMatrixDef_2 v₁) ∈ N := fun x hx => matrix_linear_mem_of_submodule_lem_138 N _ fun l hl =>
    matrix_linear_eq_zero_of_submodule_lem_44 W.core_arithmetic_prop_of_abs_lem_28 (l ∘ₗ (matrixDef_206 ℝ).flip (y - submoduleMatrixMatrixDef_2 v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (convexMeasureDef_106 γ) (hL ▸ submodule_matrix_mem_lem_38 (polynomial_rings_le_lem_1608 γ)))
      rw [matrix_eq_lem_938, matrix_eq_lem_2512, add_sub_add_left_eq_sub, core_arithmetic_eq_lem_25068, core_arithmetic_eq_lem_25068, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, matrix_linear_le_lem_2088⟩ := schemesCurvesDef_50 G g r d e h S Γ hc hconn X v₁
  have h_step_hyp_3768 : Y.π = X.π := congrArg ConvexMeasureNs2114.π t1
  have tensor_liouville_eq_lem : Y.pr = X.pr := congrArg ConvexMeasureNs2114.pr t1
  have artin_galois_le_lem_2990 : Y.b = X.b := funext fun γ => by rw [(matrix_linear_le_lem_2088 γ).1, core_arithmetic_eq_lem_15176, add_sub_cancel_right]
  have mvpoly_poly_eq_lem_1066 : ∀ γ, Y.c γ = X.c γ + matrixLinearDef_962 (X.b γ) v₁ := fun γ => by
    have h1 : matrixLinearDef_962 v₁ (X.b γ + v₁) = -matrixLinearDef_962 (X.b γ) v₁ := by
      rw [core_arithmetic_eq_lem_25068, map_add, ← core_arithmetic_eq_lem_25068, ← core_arithmetic_eq_lem_25068, matrix_linear_eq_zero_lem_84 v₁ (X.b γ), show matrixLinearDef_962 v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(matrix_linear_le_lem_2088 γ).2, core_arithmetic_eq_lem_15176, h1]
    module
  have h_step_hyp_42908 : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ submoduleMatrixSubmoduleDef ℝ B := fun p hp q hq => by
    have := (submoduleMatrixSubmoduleDef ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have det_eq_lem_132 := (matrix_linear_le_lem_1930 G d e h S Γ hc hconn g X.toConvexMeasureNs2114).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, matrix_linear_le_lem_2088⟩, ⟨by rw [h_step_hyp_3768, tensor_liouville_eq_lem]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.IsAbsPropPred42, mean G d e h S Γ hc hconn g Y.toConvexMeasureNs2114, h_step_hyp_3768 ▸ W.artin_galois_exists_of_submodule_lem,
    fun γ => ⟨artin_galois_le_lem_2990 ▸ W.mem γ, mvpoly_poly_eq_lem_1066 γ ▸ polynomial_rings_le_lem_1608 γ⟩, by rw [h_step_hyp_3768, artin_galois_le_lem_2990]; exact W.core_arithmetic_prop_of_abs_lem_28, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨tensor_liouville_eq_lem ▸ (W.pt p hp).2 _ (submodule_matrix_mem_lem_38 hx), ?_⟩, fun a ha => ?_⟩⟩, core_arithmetic_eq_lem_15176⟩
  · have := congrArg (fun Z => Z.map convexMeasureDef_642) (h_mem_hyp_3370 _ (hL ▸ submodule_matrix_mem_lem_38 hA))
    exact (polynomial_rings_eq_lem_1442 Aᵀ).symm.trans (this.trans (polynomial_rings_eq_lem_1442 A))
  · obtain ⟨s, t, rfl, -⟩ := det_eq_lem_132 a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.artin_galois_exists_of_submodule_lem γ x hx) hx)
  · have := hmem _ (n1 _ (submodule_matrix_mem_lem_38 hx) _ (submodule_matrix_mem_lem_38 hx'))
    rwa [← matrix_eq_lem_2512, polynomial_rings_eq_lem_1442] at this
  · obtain ⟨l', hl'⟩ := matrix_sum_eq_lem_104 l
    have := key l' (-μ - l ∘ₗ (matrixDef_206 ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [mvpoly_poly_eq_lem_1066, artin_galois_le_lem_2990, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (matrixLinearDef_962 _ _) by linarith)) _ (hL ▸ submodule_matrix_mem_lem_38 hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨h_step_hyp_42908 p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (polynomial_rings_not_lem_24 p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (polynomial_rings_le_lem_1756 _ (h_step_hyp_42908 p hp q hq)))), (polynomial_rings_not_lem_24 p hp q hq).1⟩
    rw [matrix_linear_eq_zero_lem_84 (submoduleMatrixMatrixDef_2 v₁), matrix_linear_eq_zero_lem_84 (submoduleMatrixMatrixDef_2 v₁)]
    simp only [core_arithmetic_eq_lem_25068, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, matrix_linear_eq_zero_lem_84, ← sub_add_sub_cancel _ y, core_arithmetic_eq_lem_25068, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (submodule_matrix_mem_lem_38 hx) _ (W.pt p hp).1) (polynomial_rings_le_lem_1756 _ (submodule_matrix_mem_lem_38 hx)))
  · obtain ⟨s, t, rfl, -⟩ := det_eq_lem_132 a ha
    rw [(t2 _).1, show toR _ = matrixDef_30 _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (submoduleMatrixSubmoduleDef ℝ B).sub_mem (matrix_linear_mem_of_submodule_lem_204 W.artin_galois_exists_of_submodule_lem γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show matrixDef_30 _ _ _ = submoduleMatrixMatrixDef_2 _ from rfl, polynomial_rings_eq_of_matrix_lem_24, matrix_eq_lem_1226, ← matrix_eq_lem_2302 ℚ, mvpoly_poly_submodule_exists_lem_6, mvpoly_poly_submodule_exists_lem_6, matrix_eq_lem_2302, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← matrix_eq_lem_1986, core_arithmetic_eq_lem_15176, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end OptimalSubvarieties.MatrixLinearNs1428
