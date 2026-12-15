import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10
import Proofs.CoreArithmetic.MixedShimuraBoundsCoreArithmeticExists
import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.ComplexAnalytic.ZPolynomialRingsNs1582

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
open PureShimuraBounds (ContainsSpecialLinear PolynomialRingsNs712 ArtinGaloisStruct594 IsCombinatoricsGraphLePred60 ArtinGaloisNs818 ConvexMeasureSitesNs)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 IsMvpolyPolyCoeffNeZeroPred ht discrFinrankLogDef_6 ConvexMeasureNs1494 IsAbelianHeightsExistsPred94)
def IsFinrankSumLePred : Prop := ∀ (K k : AlgClosureLoc10) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = OptimalSubvarieties.MatrixLinearNs1842.CoreArithmeticNs3204 K ξ \ {ξ} →
  (∀ val_fld_48 ∈ T, ∀ (k' : AlgClosureLoc10) [NumberField k'], k ≤ k' → (∀ i, val_fld_48 i ∈ k') → ConvexMeasureNs1494 k' (IsAbelianHeightsExistsPred94 ξ val_fld_48) (lam val_fld_48)) →
    discrFinrankLogDef_6 k ≤ discrFinrankLogDef_6 K + 2 * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ val_fld_48 ∈ T, lam val_fld_48
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsValExistsPred28 : Prop := ∀ D M R, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → ∀ y ∈ D.X, ∀ (k : AlgClosureLoc10) [NumberField k] (η : Fin ((S.C D).r M) × Fin ((S.C D).r M) → k),
  (S.C D).ζ 3 ∈ k → (S.C D).ζ M ∈ k → (∀ i, (η i : ℂ) = IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ M y) i) →
  (∃ ξ, IsArtinGaloisEqPred1890 (S.C D) y k ξ ∧ ht η ≤ F R * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation ((F R).factorial : ℂ) = 1 →
    IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ M y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ M y')) O → IsAbelianHeightsExistsPred94 (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y)) (IsMvpolyPolyCoeffNeZeroPred ((S.C D).θ 3 y')) O ∧
      (¬ H.ArtinGaloisNs2700 (S.C D) y O → y' ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {y} → y' ∈ PureShimura.abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {y})
def IsAbelianHeightsExistsPred74 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ c, PureShimuraBounds.Z.CoreArithmeticStruct168 (S.C D) c F (F R)
def IsArtinGaloisEqPred982 : Prop := ∀ F S, ArtinGaloisStruct594 F → PureShimuraBounds.ExplicitInequalities F S → IsAbelianHeightsExistsPred74 F S → IsValExistsPred28 (IsCombinatoricsGraphLePred60 F) S
def IsArtinGaloisEqPred950 : Prop := IsFinrankSumLePred → ∀ F S, ArtinGaloisStruct594 F → PureShimuraBounds.ExplicitInequalities F S → IsAbelianHeightsExistsPred74 F S → IsAbelianHeightsEqPred618 (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F))) S
def IsArtinGaloisEqPred276 : Prop := IsFinrankSumLePred → IsArtinGaloisEqPred492
def IsArtinGaloisEqPred386 : Prop := IsFinrankSumLePred → ∀ F S, MvpolyPolyStruct20 F S → PureShimuraBounds.PolynomialRingsNs736.IsCardExistsPred114 F → IsWittSubspaceExistsPred94 F S → IsAbelianHeightsEqPred618 F S → IsFinrankLePred74 (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 F)) S
def IsArtinGaloisEqPred1356 : Prop := IsFinrankSumLePred → CoreArithmeticNs3820 (fun F S => IsPolynomialRingsEqPred850 F S ∧ IsCoreArithmeticExistsPred296 F S ∧ IsValExistsPred28 F S ∧ IsWittSubspaceExistsPred30 F S ∧ IsWittSubspaceExistsPred94 F S ∧ IsAbelianHeightsEqPred618 F S ∧ IsFinrankLePred74 F S) fun F S => IsMvpolyPolyExistsPred232 F S ∧ IsAbelianHeightsLePred10 F S
def IsArtinGaloisEqPred2026 : Prop := IsPolynomialRingsEqPred1482 → IsProdDvdPred → PolynomialRingsNs954 → ∀ F S, MvpolyPolyStruct20 F S → IsArtinGaloisExistsPred248 F S → IsWittSubspaceEqPred242 F S → IsCoreArithmeticEqPred692 (PureShimuraBounds.artinGaloisDef (IsCombinatoricsGraphLePred60 F)) S
def IsArtinGaloisEqPred1204 : Prop := CoreArithmeticNs3820 (fun F S => PureShimuraBounds.IsArtinGaloisExistsPred554 F ∧ IsArtinGaloisExistsPred248 F S) IsPolynomialRingsLePred144
end MixedShimuraBounds
