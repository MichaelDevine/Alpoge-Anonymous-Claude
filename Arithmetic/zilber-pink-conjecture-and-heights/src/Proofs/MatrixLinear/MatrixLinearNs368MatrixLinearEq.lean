import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.MatrixLinear.MatrixLinearNs368Matrix724
import Proofs.MatrixLinear.MatrixLinearNs1428MatrixDerivEq
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs368
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_lem_13522 : CombinatoricsGraphNs978 (matrixDef_724 g r) = absDef_574 g r := Set.ext fun T => and_congr_right' (by rw [matrix_linear_eq_lem_12594])
theorem matrix_mem_lem_138 (T : ArtinGaloisNs1088 (g + r)) : matrixLinearDef_1116 T = matrix_linear_exists_lem (matrixDef_724 g r * (matrixDef_724 g r)ᵀ) T :=
  convex_measure_eq_of_zmod_lem_38 T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem closed_eq_lem_28 (𝔨 : Lie (g + r)) (T : ArtinGaloisNs1088 (g + r)) : {T' ∈ CombinatoricsGraphNs978 (matrixDef_724 g r) | -I • matrixLinearDef_1292 T' - -I • matrixLinearDef_1292 T ∈ coreArithmeticDef_62 𝔨} = OptimalSubvarieties.submoduleAbsDef 𝔨 T := by
  rw [matrix_linear_eq_lem_13522]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem matrix_linear_eq_lem_13722 (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) : IsMatrixLinearExistsPred552 := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, submodule_abs_mem_lem_20 𝔨 T = (coreArithmeticDef_62 𝔨).map (ev T) := deriv_sum_prod_eq_lem_4
  have m : ∀ 𝔨 : Lie (g + r), OptimalSubvarieties.finrankDef_12 𝔨 T = Module.finrank ℂ ((coreArithmeticDef_62 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (ArtinGaloisNs1088 (g + r)) => Module.finrank ℂ U) (deriv_sum_prod_eq_lem_4 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := artin_galois_eq_lem_7100 core_arithmetic_le_lem_4034 matrix_eq_lem_2454 matrix_eq_lem_222 MatrixLinearNs1428.matrix_linear_eq_lem_8370 MatrixLinearNs1428.matrix_linear_eq_lem_13076 (H := fun T => -I • matrixLinearDef_1292 T)
    (fun T t => by
      have := (val_fld_1812 g r T (matrix_linear_eq_lem_13522.le t)).1
      rw [← matrix_mem_lem_138]
      exact ⟨this.isUnit, complex_analytic_prop_lem_94 this⟩) (matrix_linear_eq_lem_13522.ge h.1) (tac_step_4 h.2.2) (matrix_linear_eq_lem_11170 (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [closed_eq_lem_28] at a
  rw [← matrix_mem_lem_138] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (tac_step_4 k.2.2)).imp fun U u => ?_⟩
  have i := (val_fld_5106 g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← closed_eq_lem_28 𝔨, show coreArithmeticDef_62 (𝔩 ⊓ 𝔨) = coreArithmeticDef_62 𝔩 ⊓ coreArithmeticDef_62 𝔨 from i]
  exact u

end OptimalSubvarieties.MatrixLinearNs368
