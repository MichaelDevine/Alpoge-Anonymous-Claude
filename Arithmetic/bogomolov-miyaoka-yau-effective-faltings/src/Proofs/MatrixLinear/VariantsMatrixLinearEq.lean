import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticStruct224
import Proofs.CoreArithmetic.MatrixLinearNs2608Done

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Variants

open Module
open scoped NNReal Classical

open MatrixLinearNs2608 in
theorem matrix_linear_eq_lem_9882 : Ground → CoreArithmeticNs2030 → IsMatrixLinearExistsPred186 → Variants.IsCoreArithmeticEqPred2660 := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (MatrixLinearNs2608.done G K).1
  have polynomial_rings_iff_lem_218 := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.val_fld_1538 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := core_arithmetic_eq_lem_3342 G.val_fld_1726 L Ω F t ht hg C (C.X.R 1 0) (G.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_3990 _ _ _)
    fun γ => (polynomial_rings_iff_lem_218 γ).1 1
  refine ⟨fun b => (matrix_linear_eq_lem_3690 G K N W.IsAbsExistsPred188 L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((polynomial_rings_iff_lem_218 γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    matrix_linear_eq_lem_13998 G K N W.IsAbsExistsPred188 (combinatorics_graph_exists_lem_218 G.polynomial_rings_mem_of_has_deriv_deriv_lem) (artin_galois_eq_lem_5592 G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.mvpoly_poly_eq_lem_416, inv]

end Arithmetic2.CoreArithmeticNs3662.Variants
