module

public import Proofs.PolynomialRings.PolynomialRingsBezoutNs2MvpolyPoly1122

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54

open MvPolynomial Arithmetic2.V.EffectiveForm Fintype Arithmetic2.ArtinGaloisNs1256

def ArtinGaloisGaussNs2 : Prop := ∀ G, CoreArithmeticNs3170 G → Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs54 G → ∀ (E : ArtinGaloisNs758) (s : ℕ)
  (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (κ : Type) [Fintype κ] (x : κ → E.K),
  card E.τ ≤ s → card κ ≤ s → F.Monic → PolynomialRingsNs1488 s F →
  (∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) →
  (∀ l, x l ∈ gen (fun o : Option E.τ => o.elim Y E.y) ∧
    IsIntegral (matrixLinearDef_1596 fun o : Option E.τ => o.elim Y E.y) (x l) ∧ AlgOfSize s E.y (x l)) →
  ∃ (N : ℕ) (P W : κ → Polynomial (MvPolynomial E.τ ℤ)), 0 < N ∧ N ≤ G^[40] s ∧
    F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 ∧
    ∀ l, PolynomialRingsNs1488 (G^[40] s) (P l) ∧ PolynomialRingsNs1488 (G^[40] s) (W l) ∧ (W l).Monic ∧
      (P l).eval₂ (aeval E.y).toRingHom Y =
        (N : E.K) * aeval E.y (F.resultant F.derivative F.natDegree (F.natDegree - 1)) * x l ∧
      (W l).eval₂ (aeval E.y).toRingHom ((N : E.K) * x l) = 0

def PolynomialRingsStruct148 : Prop := ∀ (K : Type) [Field K] [CharZero K] (ι μ : Type) (w : ι → K) (v : μ → K),
  (∀ l, w l ∈ matrixLinearDef_1596 v) → (∀ k, v k ∈ gen w ∧ IsIntegral (matrixLinearDef_1596 w) (v k)) →
  (∀ x ∈ gen w, IsIntegral (matrixLinearDef_1596 w) x → x ∈ matrixLinearDef_1596 v) → IsIntegrallyClosed (matrixLinearDef_1596 v)

def MvpolyPolyDerivStruct54 : Prop := ∀ (σ : Type) (s wt : ℕ) (F : Polynomial (MvPolynomial σ ℤ)), F.Monic →
  PolynomialRingsNs1488 s F → (∀ i ≤ F.natDegree, (F.coeff i).IsHomogeneous ((F.natDegree - i) * wt)) →
  (F.resultant F.derivative F.natDegree (F.natDegree - 1)).IsHomogeneous (F.natDegree * (F.natDegree - 1) * wt) ∧
    Bounded2 (8 * s ^ 2) (F.resultant F.derivative F.natDegree (F.natDegree - 1))

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsBezoutNs2.ArtinGaloisNs54
