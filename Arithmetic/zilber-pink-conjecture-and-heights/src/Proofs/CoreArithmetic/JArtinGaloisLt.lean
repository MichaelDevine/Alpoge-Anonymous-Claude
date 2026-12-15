import Proofs.CoreArithmetic.JMatrixLinearNs1014
import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.ArtinGalois.UArtinGaloisEqPart2

set_option autoImplicit false
namespace PureShimuraBounds.J
open PureShimura
variable {F : Sc} {S : WittSubspaceNs1120}
def IsArtinGaloisLtPred84 : Prop := ∀ (S : WittSubspaceNs1120) D, H.IsPolynomialRingsLtPred34 (S.C D)
theorem matrix_linear_le_lem_4 {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R) : ArtinGaloisNs2270.MatrixLinearNs466 D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem core_arithmetic_prop_lem_2620 (g : PolynomialRingsNs712 F) (n : ExplicitInequalities F S) (a : PolynomialRingsNs736.IsAbsNeZeroPred26 F) (b : PolynomialRingsNs736.IsDiffAbsExistsPred F) (c : PolynomialRingsNs736.complexAnalyticDef_104 F) (d : PolynomialRingsNs736.IsExpNormAbsExistsPred2 F S) (e : MatrixLinearNs1876.CoreArithmeticNs2082 F S) (f : PureShimuraBounds.IsPolynomialRingsEqPred F S)
    (z : Z.IsAbelianHeightsEqPred618 F S) (m : X.IsFinrankSubmoduleAbsExistsPred F S) : X.IsArtinGaloisEqPred1336 (IsCombinatoricsGraphLePred60 F) S := fun D R s => by
  have t := core_arithmetic_le_lem_846 g s 97
  rw [core_arithmetic_eq_lem_9398]
  generalize F^[97] R = Q at t
  have u := matrix_linear_le_lem_1994 t (core_arithmetic_le_lem_8 g Q)
  have v := matrix_linear_le_lem_1994 u (core_arithmetic_le_lem_8 g _)
  exact ⟨⟨v.1, matrix_linear_le_lem_4 v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (norm_abs_le_lem_8 t.1)).r 2).trans (core_arithmetic_le_lem_6268 g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.IsAbelianHeightsEqPred770) (g : PolynomialRingsNs712 F) (i : X.IsArtinGaloisEqPred1336 F S) : PureShimuraBounds.ComplexAnalyticNs108 (IsCombinatoricsGraphLePred60 F) S := fun D R s => PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260.matrix_linear_eq_lem_4618 (h S D _ (i D R s)) (core_arithmetic_le_lem_6118 g)
end PureShimuraBounds.J
