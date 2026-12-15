import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

open Arithmetic2.V.SchemeSetting

namespace Arithmetic2.ArtinGaloisNs2112

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K}

def PolynomialRingsNs1372.IsCoreArithmeticIffPred6 (Δ : PolynomialRingsNs1372 X) : WittSubspaceNs904.PolynomialRingsNs1372 X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.witt_subspace_le_lem_176, Δ.homogeneous, Δ.proper⟩

theorem PolynomialRingsNs1372.core_arithmetic_iff_lem_1054 (Δ : PolynomialRingsNs1372 X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.IsFinPlaceEqZeroPred m τ f ↔ Δ.IsCoreArithmeticIffPred6.IsFinPlaceEqZeroPred m τ f := Iff.rfl

end Arithmetic2.ArtinGaloisNs2112
