import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1714CoreArithmeticEq
import Proofs.CoreArithmetic.VojtaEffectiveVojtaConst

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2 Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.VojtaEffective

private theorem core_arithmetic_eq_lem_10870 : IsWittSubspaceEqPred1566 :=
  core_arithmetic_prop_of_deriv_lem_6 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.mvpoly_poly_eq_lem_608 MatrixLinearNs2526.artin_galois_eq_lem_1400
    (MatrixLinearNs2526.det_ne_zero_lem_18 core_arithmetic_eq_lem_22158) MatrixLinearNs2526.matrix_eq_lem_2840 ArtinGaloisNs3096.combinatorics_graph_eq_lem_2408
    ArtinGaloisNs3096.polynomial_rings_eq_lem_6494 ArtinGaloisNs3096.polynomial_rings_eq_lem_5468 ArtinGaloisNs3096.mvpoly_poly_eq_lem_420
    ArtinGaloisNs60.witt_subspace_le_lem_1142 finrank_lt_lem_22 det_ne_zero_lem_162 Field.mvpoly_poly_prime_eq_lem Field.polynomial_rings_eq_lem_4634
    Field.polynomial_rings_eq_lem_2990 Field.matrix_linear_eq_lem_8642 Field.artin_galois_mem_lem_264 Field.abelian_heights_mem_lem_28
    Field.polynomial_rings_eq_lem_1928 Field.artin_galois_eq_lem_7284 Field.artin_galois_eq_lem_2440 Field.combinatorics_graph_ne_zero_lem_184
    Field.deriv_eq_lem_318 Field.witt_subspace_eq_lem_1226 Field.matrix_linear_eq_lem_1910 Field.coeff_eq_lem_964
    Field.abs_eq_lem_274 Field.artin_galois_eq_lem_7396 Field.witt_subspace_eq_lem_2284

private theorem core_arithmetic_eq_lem_8208 : IsWittSubspaceEqPred1380 :=
  PolynomialRingsNs70.polynomial_rings_eq_lem_5774 core_arithmetic_eq_lem_4820 PolynomialRingsNs70.coreArithmeticDef_2498 PolynomialRingsNs70.abelian_heights_eq_lem_2358

private theorem core_arithmetic_eq_lem_22396 : IsWittSubspaceEqPred592 :=
  core_arithmetic_prop_lem_548 MatrixLinearNs2526.core_arithmetic_eq_lem_3742 MatrixLinearNs2526.artin_galois_eq_lem_1400 ArtinGaloisNs60.fin_place_eq_lem_34 PolynomialRingsNs106.witt_subspace_eq_lem_1648
    WittSubspaceNs1084.witt_subspace_eq_lem_2602 WittSubspaceNs1084.log_eq_lem_46 finrank_lt_lem_22 det_ne_zero_lem_162 Field.artin_galois_mem_lem_264
    Field.abelian_heights_mem_lem_28 CoreArithmeticNs3310.abelian_heights_eq_lem_878 CoreArithmeticNs3310.abelian_heights_eq_lem_2582 CoreArithmeticNs3310.witt_subspace_eq_lem_1618
    CoreArithmeticNs3310.polynomial_rings_eq_lem_416 CoreArithmeticNs3310.abelian_heights_le_lem_1126 CoreArithmeticNs3310.abelian_heights_eq_lem_2714 CoreArithmeticNs3310.abelian_heights_eq_lem_2538 CoreArithmeticNs3310.witt_subspace_le_lem_852
    CoreArithmeticNs3310.witt_subspace_le_lem_730 CoreArithmeticNs3310.matrix_linear_eq_lem_2592 CoreArithmeticNs3310.abelian_heights_eq_lem_646 CoreArithmeticNs3310.witt_subspace_eq_lem_1542
    CoreArithmeticNs3310.artin_galois_eq_lem_2486 CoreArithmeticNs3310.witt_subspace_eq_lem_1942 CoreArithmeticNs3310.abelian_heights_eq_lem_1202 CoreArithmeticNs3310.polynomial_rings_eq_lem_3940

theorem core_arithmetic_eq_lem_16718 : IsCoreArithmeticEqPred2134 := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, CoreArithmeticNs78 i G (jump^[i + j] G) := (core_arithmetic_eq_lem_4820 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, CoreArithmeticNs3170 (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (core_arithmetic_eq_lem_4820 _ ih).2.2.1
  have mid : ∀ i j, CoreArithmeticNs78 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : IsMvpolyPolyCardLePred14 (jump^[4] G) :=
    core_arithmetic_eq_lem_10870 _ _ (mid 3 1) (fun _ h => Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_17696 _ _ ⟨h₀, h⟩) fun _ h => CoreArithmeticNs1714.core_arithmetic_eq_lem_14566 _ _ ⟨h₀, h⟩ hc
  have hn : IsCardExistsPred100 (jump^[4] G) :=
    abelian_heights_eq_lem_1068 _ _ ((core_arithmetic_eq_lem_4820 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : CoreArithmeticNs78 1 (jump^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact core_arithmetic_eq_lem_22396 _ _ top (fun _ h => Arithmetic2.VojtaEffective.core_arithmetic_eq_lem_17696 _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => core_arithmetic_eq_lem_8208 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
