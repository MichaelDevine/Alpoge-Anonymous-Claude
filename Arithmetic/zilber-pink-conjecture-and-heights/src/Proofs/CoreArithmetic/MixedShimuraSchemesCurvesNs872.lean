import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticExists
import Proofs.MatrixLinear.MixedShimuraArtinGaloisNs2722

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura CoreArithmeticNs3622
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
def SchemesCurvesNs872 {g r : ℕ} {B : CoreArithmeticNs3622 g} (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (a : B.P r) (S : Set (B.P r)) : Prop :=
  ∃ (E₂ : PolynomialRingsNs280) (e₂ : _) (𝔥 : _) (G : MatrixLinearNs1520 E₂.n), MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ ∧ S.Nonempty ∧ (∀ T T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 T T') →
    ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 Z Z')) ∧ S = abelian_heights_le_lem_94 M {z | CoreArithmeticNs6 B B e₂ 𝔥 G a z}
def IsCoreArithmeticMemPred8 (S : WittSubspaceNs1120) : Prop := IsArtinGaloisDvdPred2 S fun _ r M 𝔲 B _ _ θ => ∀ a ∈ B.X r,
  MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 θ) (SchemesCurvesNs872 M 𝔲 a) ∧ MatrixLinearNs2372.F.IsAbsEqPred30 (B.X r) (polynomial_rings_iff_lem_218 θ) (SchemesCurvesNs872 M 𝔲 a)
def IsCoreArithmeticEqPred2290 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsAnalyticEventuallyPred → MeasurableExpNormStruct → IsLogNcardNormLePred → IsArtinGaloisIffPred40 → IsWittSubspaceIffPred12 → IsMatrixLinearEqPred1630 → IsMvpolyPolyMatrixExistsPred34 → ∀ S, IsArtinGaloisExistsPred122 S → IsArtinGaloisEqPred502 S → IsCoreArithmeticMemPred8 S
def IsCoreArithmeticIffPred102 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ _ _ _ 𝔲 e => ∀ M Γ, e.IsComplexAnalyticIffPred M Γ → ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ W ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) W = W →
  (IsSubmoduleAbsExistsPred86 D μ₀ Γ a W ↔ SchemesCurvesNs872 M 𝔲 (e.σ a) (abelian_heights_le_lem_94 M (e.σ '' W)))
def IsCoreArithmeticEqPred1386 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ S, SchemesCurvesGaloisNs D μ₀ Γ → ArtinGaloisNs2722 D μ₀ Γ S → MatrixLinearNs2372.F.Subvariety (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) S
def IsCoreArithmeticMemPred : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ, ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ S, IsSubmoduleAbsExistsPred86 D μ₀ Γ a S → ArtinGaloisNs2722 D μ₀ Γ S) ∧
  ∀ p ∈ matrix_linear_exists_of_coprime_lem_4 D μ₀ a, IsSubmoduleAbsExistsPred86 D μ₀ Γ a (OptimalSubvarieties.IsAbsExistsPred14 (Eqv D Γ) {p})
def IsCoreArithmeticExistsPred254 : Prop := IsComplexAnalyticExistsPred32 → MatrixLinearNs1186 → IsArtinGaloisExistsPred448 → IsComplexAnalyticIffPred12 → IsMatrixLinearExistsPred648 → IsMatrixExistsPred140 → IsWittSubspaceEqPred1246 → IsCoreArithmeticIffPred102 → IsCoreArithmeticEqPred1386 → IsCoreArithmeticMemPred → IsArtinGaloisIffPred40 → IsMatrixLinearEqPred1630 → (∃ S, IsCoreArithmeticMemPred8 S) → IsFinrankMemPred2
def AbelianHeightsStruct196 : Prop := (ZilberPink → IsCardExistsPred64) ∧ (IsCoreArithmeticMemPred → IsFinrankMemPred2 → IsMatrixLinearEqZeroPred46)
end MixedShimura
