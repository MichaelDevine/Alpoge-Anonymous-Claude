import Proofs.PolynomialRings.UniformBoundsCombinatoricsGraphNs888
import Proofs.ArtinGalois.UniformBoundsSubmodule248
import Proofs.MatrixLinear.MatrixLinearNs2082SubmoduleLt
import Proofs.CoreArithmetic.MatrixLinearNs2412CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MatrixLinearNs2082
open MatrixLinearNs2160.MatrixLinearNs718.J
open MatrixLinearNs2160.MatrixLinearNs718 (MatrixLinearNs718 matrix_linear_eq_lem_128)
open DynamicalSetting (ArtinGaloisStruct462)

theorem convexMeasureDef_2 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) : UniformBounds.CombinatoricsGraphNs804 := by
  intro W R L σ _ _ _ _ _ z s r G H s0 mvpolyPolyAbsDef_50 IsAbsSumIffPred2 D polynomial_rings_iff_lem_218
  have fr : ∀ {z : σ → L} {D}, ArtinGaloisNs1316 (k := ArtinGaloisStruct462) z D → MatrixLinearNs718 (k := ArtinGaloisStruct462) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.sum_exists_lem_6⟩
  obtain ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, mvpolyPolySumDef_62⟩ := submodule_lt_lem (fun M : Submodule ArtinGaloisStruct462 L => MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs3170 W z s G {r} (fun _ => H) M)
    (MatrixLinearNs2160.MatrixLinearNs2412.convex_measure_le_lem_46 MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 W R L σ z D s G {r} (fun _ => H) (fr polynomial_rings_iff_lem_218) s0 mvpolyPolyAbsDef_50 fun _ => IsAbsSumIffPred2)
  refine ⟨M, combinatoricsGraphDef_404, polynomialRingsDef_390, fun Ω _ _ _ _ _ U fU h_step_hyp_25160 => ?_, fun O IsConvexMeasureLePred102 a β hβ hy g hg => ?_⟩
  · have h := MatrixLinearNs2160.MatrixLinearNs2412.core_arithmetic_prop_lem_2 W R L σ z D s G {r} (fun _ => H) (fr polynomial_rings_iff_lem_218) s0 mvpolyPolyAbsDef_50 (fun _ => IsAbsSumIffPred2) M Ω U combinatoricsGraphDef_404 fU polynomialRingsDef_390 h_step_hyp_25160
    by_contra hc
    refine mvpolyPolySumDef_62 (M ⊓ U.restrictScalars ArtinGaloisStruct462) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars ArtinGaloisStruct462 := by rw [e]; exact hx
    exact this.2
  rcases val_iff_lem_404 ArtinGaloisStruct462 L polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102 with h | ⟨u, i, val_iff_lem_160, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', h_step_hyp_38630, -⟩, ch⟩ := matrixLinearDef_1116 ArtinGaloisStruct462 L polynomial_rings_iff_lem_218.fg σ u val_iff_lem_160.1
  obtain ⟨matrix_eq_zero_lem_168, ch⟩ := ch z D polynomial_rings_iff_lem_218
  have e1 : IsDerivExistsPred14 D z = 1 := by
    rw [IsDerivExistsPred14, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (polynomial_rings_iff_lem_218.dual a b).trans Matrix.one_apply.symm)
  have e2 : matrix_linear_eq_lem_128 D' z = (IsDerivExistsPred14 D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' h_step_hyp_38630 z).symm.trans e1)
  have core_arithmetic_eq_lem_4396 := fun m g γ => (val_exists_lem_172 ArtinGaloisStruct462 L polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).2.1 u i m g γ val_iff_lem_160 un
  have matrix_eq_lem_2474 := (map_ne_zero O.valuation).2 matrix_eq_zero_lem_168
  have h_val_eq_hyp_2 := (map_ne_zero O.valuation).2 hβ
  have matrix_linear_prop_lem_322 : MatrixLinearNs2160.MatrixLinearNs2412.CoreArithmeticNs1746 ArtinGaloisStruct462 O u i := ⟨IsConvexMeasureLePred102.2, val_iff_lem_160.2.1, fun P hP => by
    have := val_iff_lem_160.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := MatrixLinearNs2160.MatrixLinearNs2412.val ArtinGaloisStruct462 MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_7804 MatrixLinearNs2160.MatrixLinearNs2412.matrix_linear_eq_lem_8648 MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_536 MatrixLinearNs2160.MatrixLinearNs718.polynomial_rings_prop_of_matrix_det_lem_6 MatrixLinearNs2160.MatrixLinearNs718.matrix_linear_eq_lem_3254 W R L σ z D s G {r} (fun _ => H) (fr polynomial_rings_iff_lem_218) s0 mvpolyPolyAbsDef_50 (fun _ => IsAbsSumIffPred2)
    M O u i D' (IsDerivExistsPred14 D u ^ (s * a) * β ^ s) combinatoricsGraphDef_404 polynomialRingsDef_390 (fr h_step_hyp_38630) matrix_linear_prop_lem_322 (mul_ne_zero (pow_ne_zero _ matrix_eq_zero_lem_168) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (IsDerivExistsPred14 D u)⁻¹ * u i / (IsDerivExistsPred14 D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact matrix_linear_ne_zero_lem_4 matrix_eq_lem_2474 h_val_eq_hyp_2 h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (core_arithmetic_eq_lem_4396 _ _ _).2 (matrix_linear_le_lem_1238 matrix_eq_lem_2474 h_val_eq_hyp_2 ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (mvpolyPolySumDef_62 M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => matrix_linear_ne_zero_lem_16 matrix_eq_lem_2474 l ((core_arithmetic_eq_lem_4396 _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((core_arithmetic_eq_lem_4396 _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact matrix_linear_lt_lem_10 matrix_eq_lem_2474 h_val_eq_hyp_2 un.2.1 s0 ((core_arithmetic_eq_lem_4396 _ _ _).1 (h' η hη))
end UniformBounds.MatrixLinearNs2082
