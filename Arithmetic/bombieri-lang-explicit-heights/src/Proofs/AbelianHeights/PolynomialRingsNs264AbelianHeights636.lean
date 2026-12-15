import Proofs.ArtinGalois.ArtinGaloisNs2842AbelianHeights484
import Proofs.WittSubspace.AbelianHeightsStateNsLogHeightSubmodule
import Proofs.WittSubspace.AmpleCotangentTangent2

namespace Arithmetic2.PolynomialRingsNs264
def abelianHeightsDef_636 (g : ℕ) : ℕ := ack 12 (g + 5)
def abelianHeightsDef_576 (n : ℕ) : ℕ := n * AbelianHeightsStateNs.MatrixLinearNs108 abelianHeightsDef_636 n
def mvpolyPolyDef_1250 (n d : ℕ) : ℕ := n * AbelianHeightsStateNs.lift abelianHeightsDef_636 (fun g d => abelianHeightsDef_636 (g + d)) n d
end Arithmetic2.PolynomialRingsNs264

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open NumberField Height MvPolynomial Module AmpleCotangent

def IsMvpolyPolyFinrankExistsPred98 (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : WittSubspaceNs30 ρ), s.IsMvpolyPolyPropPred130 g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (AbelianHeightsStateNs.coeffHeight ρ + c * AbelianHeightsStateNs.coeffHeight fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def WittSubspaceNs436 : Prop := ∀ combinatoricsGraphDef_72 𝒟 A B C,
  (AbelianHeightsStateNs.IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 A B C → IsMvpolyPolyFinrankExistsPred98 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (ArtinGaloisNs2842.ConvexMeasureNs48 combinatoricsGraphDef_72 𝒟 A B C → IsMvpolyPolyFinrankExistsPred98 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def IsAbelianHeightsEqPred594 : Prop := ∀ c A B C, IsMvpolyPolyFinrankExistsPred98 c A B C Set.univ → MvpolyPolyAbsStruct28

def IsComputableEqPred48 : Prop := Computable abelianHeightsDef_576 ∧ Computable₂ mvpolyPolyDef_1250 ∧
  IsMvpolyPolyFinrankExistsPred98 1 abelianHeightsDef_576 mvpolyPolyDef_1250 mvpolyPolyDef_1250 Set.univ

theorem abelian_heights_prop_lem_526 (of : WittSubspaceNs436) (named : AbelianHeightsStateNs.ExplicitInequalities) (bound : AbelianHeightsStateNs.AbelianHeightsNs578)
    (h : WittSubspaceNs424.PolynomialRingsNs780 abelianHeightsDef_636 fun g d => abelianHeightsDef_636 (g + d)) :
    IsMvpolyPolyFinrankExistsPred98 1 abelianHeightsDef_576 mvpolyPolyDef_1250 mvpolyPolyDef_1250 Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end Arithmetic2.PolynomialRingsNs264
