module
public import Proofs.NumberField.NumberFieldKaehlerIdeal

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def aux_sym_5276 (hM : 0 < M) : aux_sym_10374 g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def auxDef_13540 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (c : aux_sym_10374 g M) :
    intermediateFieldMvpolyAlgHomDef_5 hM ρ :=
  ⟨ρ (X c) / ρ (X (aux_sym_5276 hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def mvpolyAlgHomSumDef {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] (a : aux_sym_10374 g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' (auxDef_13540 hM ρ c)

def numberFieldMvpolyCoeffDef_3 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def mvpolyMatrixIdealDef_7 (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) :
    Ideal (MvPolynomial (aux_sym_10374 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * aux_sym_3667 M τ z (σ c))

def mvpolyMatrixRingHomDef_3 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * aux_sym_3667 M τ z (σ c)) P

open Classical in
def mvpolyMatrixRingHomDef_22 {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    mvpolyMatrixRingHomDef_3 s τ σ ε h.choose.1 z / mvpolyMatrixRingHomDef_3 s τ σ ε h.choose.2 z
  else 0

def mvpolyMatrixDetDef_8 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
    (ε : aux_sym_10374 g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
        (Pi.single k 1)).det

end aux_sym_5167.aux_sym_6953
