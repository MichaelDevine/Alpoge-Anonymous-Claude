import Proofs.ArtinGalois.TowerBoundsMvpolyPolyEq
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186
import Proofs.CoreArithmetic.SharpFormCoreArithmetic1056
import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930

noncomputable section
namespace Arithmetic2.TowerBounds
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels

def IsFinrankSeparableExistsPred : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (Exceptional g fun _ : Unit => θ) → Bounded2 g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded2 ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def LinearRecurrenceNs50 : Prop := PolynomialRingsNs10.MvpolyPolyMatrixStruct34 → IsFinrankSeparableExistsPred
def IsPolynomialRingsEqPred128 : Prop := WittSubspaceNs1084.MvpolyPolyDerivStruct36 → WittSubspaceNs1084.MvpolyPolyDerivStruct26 → WittSubspaceNs1084.MvpolyPolyDerivStruct10 → IsFinrankSeparableExistsPred →
  (∀ (P : Pair) (f : P.K), P.IsSumProdExistsPred2 1 0 f → IsValExistsPred36 P 1 0 f) →
  ∀ A e err, IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) A e err →
    IsMvpolyPolyEqPred92 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def IsPolynomialRingsEqPred388 : Prop := WittSubspaceNs188 → ∀ e err, CoreArithmeticNs2792 e err → IsArtinGaloisLePred102 e err
def CoreArithmeticNs2302 : Prop := (∀ g j, polynomialRingsDef_964 g j ≤ threeFold g j) → IsLogEqPred8 → IsLogEqPred18

end Arithmetic2.TowerBounds
