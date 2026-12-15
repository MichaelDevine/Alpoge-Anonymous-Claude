import Proofs.PolynomialRings.PureShimuraBoundsMvpolyPolyAbs
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial

def MatrixLinearNs942 {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, PolynomialRingsNs8 b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def MatrixLinearNs1342 : Prop := ∀ (D : PolynomialRingsNs280) R U, ArtinGaloisNs818 D R → MatrixLinearNs1292.WittSubspaceNs628 R U → D.Sub U → (IsAbsExistsPred6 D.L D.y₀ U).Nonempty → ∃ (H : PolynomialRingsNs280) (α : _) (z : _),
  ArtinGaloisNs818 H (F R) ∧ MatrixLinearNs1734 (F R) α ∧ IsArtinGaloisEqPred1018 ℝ (F R) z ∧ MatrixLinearNs898 H D α z ∧ IsAbsExistsPred6 D.L D.y₀ U = (submoduleMatrixMatrixDef_2 α *ᵥ · + z) '' H.X
def IsMvpolyPolyCardExistsPred32 : Prop := IsSubmodulePropPred4 fun D C M R => ∀ Γ, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ S, IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ R S → MatrixLinearNs942 (F R) D.X (C.θ M) S
def IsArtinGaloisExistsPred554 : Prop := IsSubmodulePropPred4 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ArtinGaloisNs80 D.L D.y₀ θ' M (F R) ζ' ∧ PureShimuraBounds.F.CombinatoricsGraphNs618 D (C.θ M) θ' ζ' a ∧
    ∀ b S, ContainsSpecialLinear b → MatrixLinearNs942 b D.X (C.θ M) S → IsMvpolyPolyAbsExistsPred52 D.L D.y₀ θ' (A 9 b) S
def IsMatrixLinearEqPred1446 : Prop := ∀ (D : PolynomialRingsNs280) M Γ, 0 < M → D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ S V W, Optimal D.L D.y₀ Γ V W →
  IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp2 D.L D.y₀ Γ W (V ∩ S)
def IsArtinGaloisEqPred2206 : Prop := ∀ F, PolynomialRingsNs712 F → MatrixLinearNs1292.CoreArithmeticNs3092 F → MatrixLinearNs1292.IsMatrixExistsPred66 F → MatrixLinearNs1342 (IsCombinatoricsGraphLePred60 F)
def IsArtinGaloisEqPred1528 : Prop := ∀ F, ArtinGaloisStruct594 F → IsArtinGaloisExistsPred504 F → MatrixLinearNs1342 F → IsMvpolyPolyCardExistsPred32 (IsCombinatoricsGraphLePred60 F)
def IsMatrixLinearEqPred862 : Prop := PureShimuraBounds.F.IsArtinGaloisLtPred6 → PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28 → IsMatrixLinearEqPred1446 → ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → IsMvpolyPolyCardExistsPred32 F → CoreArithmeticNs120

end PureShimuraBounds.Q
