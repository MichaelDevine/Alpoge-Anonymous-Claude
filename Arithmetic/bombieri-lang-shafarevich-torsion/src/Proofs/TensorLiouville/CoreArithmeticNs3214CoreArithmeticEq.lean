import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22
import Proofs.TensorLiouville.ArtinGaloisNs674SumEq2258
set_option autoImplicit false

open Filter Topology SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
open Matrix hiding vec
open scoped InnerProductSpace

namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem core_arithmetic_eq_lem_20120 : LinIndepSubmoduleMatrixStruct2 → IsMatrixDetExpEventuallyPred → IsTensorLiouvilleEqZeroPred := by
  intro gp core_arithmetic_eq_lem_10620 B _ _ _ n r O θ 𝓗 h p Φ t₀ x matrix_linear_eq_lem_6810 m hx pos
  obtain ⟨C, A, Y, C0, -, MatrixLinearNs1718, du, -, ho⟩ := h.frame _ m
  obtain ⟨y, matrix_linear_eq_lem_5210, sp, e⟩ := (gp _ p fun a => ev (x a (Φ t₀))).2.2.2.2.2 pos
  obtain ⟨K, K0, hK⟩ := matrix_linear_eq_lem_6810.differentiableAt.isBigO_sub.exists_nonneg
  have euclid_norm_eq_lem_8 : ∀ β : Fin r → ℂ, matrixNormSumDef β = ‖ev β‖ ^ 2 := fun β => (EuclideanSpace.norm_sq_eq (ev β)).symm
  refine core_arithmetic_eq_lem_10620 p (fun t => Matrix.of fun a b => ⟪ev (Y (Φ t) *ᵥ (y a).ofLp), ev (x b (Φ t))⟫_ℂ) _ t₀ 0 (p * (C * K ^ 3)) (fun a b => ?_) pos ?_ ?_
  · exact (ArtinGaloisNs674.sum_eq_of_diff_lem matrix_linear_eq_lem_6810 (ho _ (hx b).1) fun i => star ((y a).ofLp i)).congr (.of_forall fun t => (ArtinGaloisNs674.sum_eq_lem_2258 _ _ _).symm)
  · refine Eq.trans (congrArg (fun M : Matrix (Fin p) (Fin p) ℂ => ‖M.det‖ ^ 2) (Matrix.ext fun a b => ?_)) e
    exact congrArg (fun u => ⟪ev u, ev (x b (Φ t₀))⟫_ℂ) ((congrArg (· *ᵥ (y a).ofLp) MatrixLinearNs1718).trans (one_mulVec _))
  · filter_upwards [matrix_linear_eq_lem_6810.continuousAt.eventually du, hK.bound] with t d l
    have g := gp _ p fun a => ev (x a (Φ t))
    refine ⟨_, fun a b => (congrArg norm (sub_self _)).trans_le (norm_zero.trans_le (by positivity)),
      ArtinGaloisNs674.abelian_heights_le_lem_14 g.2.1 C0 (norm_nonneg _) l (g.2.2.2.2.1 fun a => ev (Y (Φ t) *ᵥ (y a).ofLp)) fun a => ?_⟩
    have q := d.2.2 (y a).ofLp
    have u : ‖ev (y a).ofLp‖ = 1 := matrix_linear_eq_lem_5210.1 a
    have z : ‖ev (0 : Fin r → ℂ)‖ = 0 := norm_zero
    rw [ArtinGaloisNs674.matrix_linear_mem_lem_2370 (fun b => (hx b).2 _) (sp.le (Submodule.subset_span ⟨a, rfl⟩)), euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, u, z] at q
    nlinarith [sq_nonneg ‖ev ((θ (Φ t₀) (Φ t - Φ t₀))ᴴ *ᵥ (y a).ofLp)‖]
end ProjectiveVarieties.CoreArithmeticNs3214
