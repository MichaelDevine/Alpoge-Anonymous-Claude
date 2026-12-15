module
public import Proofs.WittSubspace.WittSubspaceNs1034MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V (abelianHeightsDef_36)

theorem mvpoly_poly_abs_lt_lem : IsMvpolyPolyEqPred4 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, abelianHeightsDef_36]
  | add p q hp hq => simp only [specialize, abelianHeightsDef_36, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, abelianHeightsDef_36, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
