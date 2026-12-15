import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.CoreArithmetic.WittSubspaceNs1172RingSumEq20

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace WittSubspaceNs1172

def contDef_44 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem core_arithmetic_eq_lem_20418 (n : ℕ) (T : S →L[ℂ] S) : sumDef_8 n (matrix_linear_eq_lem_166 T) = matrix_linear_eq_lem_166 (sumDef_8 n T) := by
  show sumDef_8 n (contDef_44 S T) = contDef_44 S (sumDef_8 n T)
  simp only [sumDef_8, card_abs_prod_le_lem, map_sum, map_smul, aeval_algHom_apply]
theorem core_arithmetic_eq_lem_636 {n : ℕ} {T : S →L[ℂ] S} (h : IsTensorLiouvilleEqZeroPred2 n T) : IsTensorLiouvilleEqZeroPred2 n (matrix_linear_eq_lem_166 T) :=
  (aeval_algHom_apply (contDef_44 S) T _).trans ((congrArg (contDef_44 S) h).trans (map_zero _))
theorem core_arithmetic_eq_lem_714 {T X : S →L[ℂ] S} {c : ℂ} (h : ConvexMeasureNs1494 T X c) : ConvexMeasureNs1494 (matrix_linear_eq_lem_166 T) (matrix_linear_eq_lem_166 X) c := by
  have a : contDef_44 S (T * X - X * T) = contDef_44 S (c • X) := congrArg (contDef_44 S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem core_arithmetic_eq_lem_11670 {L Λ h : S →L[ℂ] S} (s : TensorLiouvilleStruct50 L Λ h) : TensorLiouvilleStruct50 (matrix_linear_eq_lem_166 L) (matrix_linear_eq_lem_166 Λ) (matrix_linear_eq_lem_166 h) := by
  have a := congrArg (contDef_44 S) s.prop_fld_2216
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, core_arithmetic_eq_lem_714 s.hL, core_arithmetic_eq_lem_714 s.hΛ, s.nil.map (contDef_44 S)⟩
theorem core_arithmetic_eq_lem_23164 (P : MatrixLinearNs696 S) : matrix_linear_eq_lem_166 P.T = matrix_linear_eq_lem_166 P.N + I • (matrix_linear_eq_lem_166 P.L - matrix_linear_eq_lem_166 P.Λ) := by
  show contDef_44 S (P.N + I • (P.L - P.Λ)) = contDef_44 S P.N + I • (contDef_44 S P.L - contDef_44 S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem core_arithmetic_prop_lem_1244 {x x' y y' : S →L[ℂ] S} (a : MatrixLinearNs42 (matrix_linear_eq_lem_166 x) (matrix_linear_eq_lem_166 x')) (b : MatrixLinearNs42 (matrix_linear_eq_lem_166 y) (matrix_linear_eq_lem_166 y')) :
    MatrixLinearNs42 (matrix_linear_eq_lem_166 (x + y)) (matrix_linear_eq_lem_166 (x' + y')) := fun u v => core_arithmetic_eq_lem_2566 a b u v
theorem core_arithmetic_prop_lem_356 {x x' y y' : S →L[ℂ] S} (a : MatrixLinearNs42 (matrix_linear_eq_lem_166 x) (matrix_linear_eq_lem_166 x')) (b : MatrixLinearNs42 (matrix_linear_eq_lem_166 y) (matrix_linear_eq_lem_166 y')) :
    MatrixLinearNs42 (matrix_linear_eq_lem_166 (x * y)) (matrix_linear_eq_lem_166 (y' * x')) := fun u v => core_arithmetic_eq_lem_12912 a b u v

end WittSubspaceNs1172

open WittSubspaceNs1172 in
theorem core_arithmetic_mem_lem_686 : TensorLiouvilleStruct28 → TensorLiouvilleStruct42 → IsMatrixLinearMemPred6 := by
  intro A1 A2 S _ _ P h
  have core_arithmetic_mem_lem_184 : P.N ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (by simp)
  have matrixLinearDef_444 : P.L ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (by simp)
  have h_mem_hyp_1864 : P.Λ ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := Algebra.subset_adjoin (by simp)
  have matrix_linear_ne_zero_lem_350 : P.T ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := add_mem core_arithmetic_mem_lem_184 (P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem (sub_mem matrixLinearDef_444 h_mem_hyp_1864) I)
  have log_height_discr_finrank_exists_lem : P.h ∈ P.mvpoly_poly_exists_of_ideal_prime_lem := h.sl.prop_fld_2216 ▸ sub_mem (mul_mem matrixLinearDef_444 h_mem_hyp_1864) (mul_mem h_mem_hyp_1864 matrixLinearDef_444)
  have sum_mem_lem_1264 : MatrixLinearNs42 (matrix_linear_eq_lem_166 P.T) (matrix_linear_eq_lem_166 P.T) := by
    rw [core_arithmetic_eq_lem_23164]; exact core_arithmetic_eq_lem_12562 h.val_fld_1368 h.val_fld_524
  obtain ⟨h_mem_hyp_2170, -, h_eq_hyp_8204⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.mvpoly_poly_exists_of_ideal_prime_lem ∧ x' ∈ P.mvpoly_poly_exists_of_ideal_prime_lem ∧ MatrixLinearNs42 (matrix_linear_eq_lem_166 x) (matrix_linear_eq_lem_166 x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨matrix_linear_ne_zero_lem_350, matrix_linear_ne_zero_lem_350, sum_mem_lem_1264⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, core_arithmetic_prop_lem_1244 a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, core_arithmetic_prop_lem_356 a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem a.1 _, P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem a.2.1 _, fun u v => core_arithmetic_eq_lem_4270 c a.2.2 u v⟩).2
  have matrixLinearDef_1370 : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.matrixLinearDef_1292).2.2.2.2.1
  obtain ⟨CoreArithmeticNs3744, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (matrix_linear_eq_lem_166 P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (core_arithmetic_eq_lem_636 h.matrixLinearDef_1292)
  have s0 := fun X c => (CoreArithmeticNs3744 (matrix_linear_eq_lem_166 P.T) X c).2
  have h_step_hyp_6698 : sumDef_8 P.n (matrix_linear_eq_lem_166 P.T) = matrix_linear_eq_lem_166 P.σ := core_arithmetic_eq_lem_20418 _ _
  rw [h_step_hyp_6698] at s s2 s1 s0
  have sl := core_arithmetic_eq_lem_11670 h.sl
  obtain ⟨⟨r1, r2, matrix_linear_le_lem_238⟩, ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388⟩, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136⟩ := ideal_exists_of_prime_lem (c := P.supp_coeff_eq_lem_16) (p := P.derivDef_8) (q := P.IsPolynomialRingsExistsPred102) (d' := P.d')
    (p' := P.matrixLinearDef_1004) (q' := P.matrixLinearDef_476) sl.prop_fld_2216 sl.hΛ (h.val_fld_682.map (contDef_44 S)) (h.val_fld_3842.map (contDef_44 S)) h.sq h.ArtinGaloisNs1516 h.hd rfl h.CombinatoricsGraphNs1088 rfl rfl (core_arithmetic_eq_lem_23164 P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.val_fld_1368 h.prop_fld_1966
  refine ⟨r1, r2, matrix_linear_le_lem_238, h_eq_hyp_8204, matrixLinearDef_1370, h_mem_hyp_2170, log_height_discr_finrank_exists_lem, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, matrix_linear_le_lem_1950, val_fld_864, fun y hy => ?_, prop_fld_2136⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.mvpoly_poly_exists_of_ideal_prime_lem, MatrixLinearNs42 (matrix_linear_eq_lem_166 y) (matrix_linear_eq_lem_166 y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, core_arithmetic_mem_lem_184, h.val_fld_1368⟩, ⟨_, h_mem_hyp_1864, h.val_fld_524⟩, ⟨_, matrixLinearDef_444, h.val_fld_524.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.mvpoly_poly_exists_of_ideal_prime_lem.smul_mem (one_mem _) _, fun u v => core_arithmetic_eq_lem_10484 r core_arithmetic_eq_lem_8380 u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', core_arithmetic_prop_lem_1244 a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, core_arithmetic_prop_lem_356 a b⟩

end ProjectiveVarieties.CoreArithmeticNs3214
