import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.CoreArithmetic.JMatrixLinearNs718

set_option autoImplicit false
namespace PureShimuraBounds.ArtinGaloisNs2080
open PureShimura ArtinGaloisNs2270
def IsCoreArithmeticEqPred2998 (F : ℕ → ℕ) (S : WittSubspaceNs1120) : Prop := ∀ D R, ArtinGaloisNs818 D R → IsArtinGaloisMemPred6 F (S.C D) (F R)
def IsCoreArithmeticEqPred544 : Prop := ∀ F S, PolynomialRingsNs712 F → ExplicitInequalities F S → PolynomialRingsNs736.CombinatoricsGraphNs366 F → PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F → PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S → PolynomialRingsNs1194.IsPolynomialRingsLePred28 F S → IsCoreArithmeticEqPred2998 (IsCombinatoricsGraphLePred60^[3] F) S
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem artin_galois_eq_lem_8278 (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (g : PolynomialRingsNs712 F) (i : IsCoreArithmeticEqPred2998 F S) : X.IsFinrankSubmoduleAbsExistsPred (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := matrix_linear_le_lem_2338 F g D _ _ (i D R s)
  have e : IsCombinatoricsGraphLePred60 F (F R) ≤ IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F) R := ((J.core_arithmetic_eq_lem_8354 g).mono (J.combinatorics_graph_le_lem_2134 g R)).trans (J.abs_le_of_mono_lem_12 (J.core_arithmetic_eq_lem_8354 g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, core_arithmetic_eq_lem_17296 a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem core_arithmetic_eq_lem_616 (norm_sum_eq_lem_28 : MatrixLinearNs2598) (g : PolynomialRingsNs712 F) (i : IsCoreArithmeticEqPred2998 F S) : X.MatrixLinearNs2598 (IsCombinatoricsGraphLePred60 F) S := fun D R k s f =>
  (norm_sum_eq_lem_28 F D _ _ k (i D R s) f).imp fun _ h => ⟨core_arithmetic_eq_lem_17296 h.1 (core_arithmetic_le_lem_4370 g (by decide)), h.2⟩
end PureShimuraBounds.ArtinGaloisNs2080
