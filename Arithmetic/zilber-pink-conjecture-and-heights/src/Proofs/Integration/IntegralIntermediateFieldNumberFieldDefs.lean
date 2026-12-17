module
public import Proofs.NumberField.NumberFieldMatrixFinrank16

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module IsDedekindDomain MvPolynomial

variable {g : ℕ}

structure AuxNs1953 (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  fld_143 : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

namespace AuxNs1953

variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)

def integralRingHomAlgHomDef (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def AuxNs315 : Prop := ∀ s : L →+* ℂ, 0 < m.integralRingHomAlgHomDef s ∧ m.integralRingHomAlgHomDef s < ⊤

end AuxNs1953

def aux_sym_3788 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)

def IsAbovePlaceInternal {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1

def normalizedLogAbs_2 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((aux_sym_3788 w' c : ℝ) * aux_sym_3788 w (Ideal.absNorm w.asIdeal : L) /
      aux_sym_3788 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)

def InLogLatticeInternal {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (O : ValuationSubring K')
    (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))

namespace AuxNs1953

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)

def kaehlerAlgHomCoeffDef (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

def numberFieldAlgHomDef_16 {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') :
    Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ InLogLatticeInternal O (algebraMap L' K' c) (m.kaehlerAlgHomCoeffDef L' K') ∧
    t = normalizedLogAbs_2 w w' c}

def intermediateFieldNumberFieldIdealDef (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨅ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L'))
    (_ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (_ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) (_ : IsAbovePlaceInternal w w'),
    ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
      (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.numberFieldAlgHomDef_16 w w' O)

def ennrealSumDef_2 : EReal :=
  ((∑' w : HeightOneSpectrum (𝓞 L), (m.intermediateFieldNumberFieldIdealDef w).toENNReal : ENNReal) : EReal) -
    ((∑' w : HeightOneSpectrum (𝓞 L), (-m.intermediateFieldNumberFieldIdealDef w).toENNReal : ENNReal) : EReal)

def ringHomComplexLogDef : EReal :=
  -(m.ennrealSumDef_2 + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s))

end AuxNs1953

def mvpolyMatrixIdealDef_10 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    Ideal (MvPolynomial (aux_sym_10374 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    fun c z => aux_sym_3667 M τ z c)

def mvpolyMatrixIdealDef_3 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) :
    Prop :=
  Ideal.map (MvPolynomial.map i) (mvpolyMatrixIdealDef_10 L i τ M) = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M

def mvpolyMatrixRingHomDef_8 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) : Prop :=
  RingHom.ker ρ = mvpolyMatrixIdealDef_10 L i τ M

def intermediateFieldMvpolyAlgHomDef_5 {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) : IntermediateField L F :=
  IntermediateField.adjoin L
    (Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))

def numberFieldMvpolyMatrixDef_45 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.ringHomComplexLogDef ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

def numberFieldMvpolyMatrixDef_29 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.ringHomComplexLogDef ≤ ((2 * logHeight y + C : ℝ) : EReal)

theorem aux_lem_14932 (hθ : numberFieldMatrixFinrankDef_14) (hc : numberFieldMvpolyMatrixDef_29) : numberFieldMvpolyMatrixDef_45 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h₁⟩ := hθ g ε hε
  obtain ⟨M₂, hM₂, h₂⟩ := hc g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) d
  obtain ⟨C₂, hC₂⟩ := h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) d
  refine ⟨C₁ + C₂, fun τ hτ L _ _ i y hd hy hζ h_step_45035 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := hC₁ τ hτ L i y hd hy
  have a₂ := hC₂ τ hτ L i y hd hy hζ h_step_45035 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith

end aux_sym_5167.aux_sym_6953
