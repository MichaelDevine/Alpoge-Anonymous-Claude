module
public import Proofs.AbelianHeights.Smul

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def IsMatrixLinearLtPred38 (hM : 0 < M) : CoreArithmeticNs3768 g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def IsDiffMatrixMatrixEventuallyPred {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (c : CoreArithmeticNs3768 g M) :
    mvpolyPolyDef_804 hM ρ :=
  ⟨ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def mvpolyPolyDef_894 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (mvpolyPolyDef_804 hM ρ) K'] (a : CoreArithmeticNs3768 g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (mvpolyPolyDef_804 hM ρ) K' (IsDiffMatrixMatrixEventuallyPred hM ρ c)

def IsPrimeSpectrumPropPred20 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def mvpolyPolyIdealDef_146 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) :
    Ideal (MvPolynomial (CoreArithmeticNs3768 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * matrixDef_362 M τ z (σ c))

def mvpolyPolyDef_88 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * matrixDef_362 M τ z (σ c)) P

open Classical in
def mvpolyPolyDef_1036 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (CoreArithmeticNs3768 g M) L × MvPolynomial (CoreArithmeticNs3768 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    mvpolyPolyDef_88 s τ σ ε h.choose.1 z / mvpolyPolyDef_88 s τ σ ε h.choose.2 z
  else 0

def mvpolyPolyDef_400 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (ε : CoreArithmeticNs3768 g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  mvpolyPolyDef_1036 s τ σ ε ρ ((m.coeff : mvpolyPolyDef_804 hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyPolyDef_1036 s τ σ ε ρ ((m.coord j : mvpolyPolyDef_804 hM ρ) : F)) z
        (Pi.single k 1)).det

end Arithmetic2.AbelianHeights
