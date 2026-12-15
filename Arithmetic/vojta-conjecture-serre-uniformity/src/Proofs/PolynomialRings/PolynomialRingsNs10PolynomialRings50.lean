module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

def polynomialRingsDef_50 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def polynomialRingsDef_944 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def IsMvpolyPolyCoeffExistsPred18 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ) (x : E.K), AlgOfSize g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded2 g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, Bounded2 (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def MvpolyPolyCoeffStruct32 : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded2 g (W.coeff i)) → ∀ j, Bounded2 ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def MvpolyPolyCardStruct64 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, Bounded2 s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def PolynomialRingsNs192 : Prop := MvpolyPolyCoeffStruct32 → MvpolyPolyCardStruct64 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, Bounded2 g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, Bounded2 (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional (polynomialRingsDef_944 g) z

def IsPolynomialRingsLePred44 : Prop := ∀ G G', Lift G G' → ∀ g, polynomialRingsDef_944 g ≤ G' g

def IsPolynomialRingsEqPred1380 : Prop := IsMvpolyPolyCoeffExistsPred18 → MvpolyPolyCoeffStruct32 → MvpolyPolyCardStruct64 → PolynomialRingsNs192 → IsPolynomialRingsLePred44 → IsArtinGaloisEqPred1396

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
