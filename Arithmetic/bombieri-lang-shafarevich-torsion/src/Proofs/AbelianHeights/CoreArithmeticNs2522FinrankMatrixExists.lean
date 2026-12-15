import Proofs.WittSubspace.CoreArithmeticNs2522MatrixMatrix44
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone

namespace CoreArithmeticNs2522

open NumberField Height Matrix Module Real SchemesCurvesGaloisNs4

def IsFinrankMatrixExistsPred : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : AlgClosureLoc10) [NumberField K] (X : SchemesCurvesNs602 K) (S : Finset (ArtinGaloisNs2550 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ ArtinGaloisNs1088 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, ArtinGaloisNs3078 X w) → SchemesCurvesStruct78 (U := U) t u → CoreArithmeticNs1168.K.MatrixLinearNs1282 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end CoreArithmeticNs2522
