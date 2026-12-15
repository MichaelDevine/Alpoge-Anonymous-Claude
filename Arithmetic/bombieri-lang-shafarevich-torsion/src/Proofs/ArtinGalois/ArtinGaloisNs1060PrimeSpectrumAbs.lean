module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060
open NumberField IsDedekindDomain

section SchemesCurvesNs112
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

def IsPrimeSpectrumValAbsExistsPred2 (w : HeightOneSpectrum (𝓞 L)) : Set K :=
  {t | ∃ e : L, w.valuation L e ≤ 1 ∧ t = algebraMap L K e}

def primeSpectrumDef_60 (w : HeightOneSpectrum (𝓞 L)) {g m : ℕ} (u : Fin g → K) (s : K) (b : Fin m → K) :
    Subring K :=
  Subring.closure (IsPrimeSpectrumValAbsExistsPred2 w ∪ Set.range u ∪ {s⁻¹} ∪ Set.range b)

end SchemesCurvesNs112

def ArtinGaloisSpreadNs6 : Prop := IsFinrankPrimeNeZeroPred →
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g δ l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (D : Fin g → Derivation L K K), l.Prime →
    (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    (∀ i j, D j (u i) = if i = j then 1 else 0) →
    ∃ (h : MvPolynomial (Fin g) L) (m : ℕ) (b : Fin m → K)
      (P : Fin m → Polynomial (MvPolynomial (Fin g) L)),
      (∀ d, w.valuation L (h.coeff d) ≤ 1) ∧ (∃ d, w.valuation L (h.coeff d) = 1) ∧
      MvPolynomial.aeval u h ≠ 0 ∧
      (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
        ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0) ∧
      (∀ x : K, ∃ r ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b,
        ∃ s ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b, s ≠ 0 ∧ x * s = r) ∧
      ∀ j k, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j (b k) ∈
        primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b

def MvpolyPolyPrimeSpectrumStruct10 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (g m : ℕ) (w : HeightOneSpectrum (𝓞 L))
    (h : MvPolynomial (Fin g) L) (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [Algebra L Ω],
    (∀ d, w.valuation L (h.coeff d) ≤ 1) → (∃ d, w.valuation L (h.coeff d) = 1) →
    (∀ k, (P k).Monic) →
    ∃ (E : IntermediateField L Ω) (_ : NumberField E) (h_prime_spectrum_hyp_2 : HeightOneSpectrum (𝓞 E))
      (u₀ : Fin g → E), IsAbovePlace w h_prime_spectrum_hyp_2 ∧ (∀ i, h_prime_spectrum_hyp_2.valuation E (u₀ i) ≤ 1) ∧
      h_prime_spectrum_hyp_2.valuation E (MvPolynomial.eval u₀ (h.map (algebraMap L E))) = 1 ∧
      ∀ k, (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).Splits

def IsFinrankMemPred : Prop :=
  ∀ (L K Ω : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω]
    [Algebra L Ω] [IsScalarTower L K Ω] (E : IntermediateField L Ω) [FiniteDimensional L E]
    (g δ : ℕ) (u : Fin g → K),
    (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    let h_eq_hyp_9212 := IntermediateField.adjoin E (Set.range (algebraMap K Ω))
    let φ : K →+* h_eq_hyp_9212 := (algebraMap K Ω).codRestrict h_eq_hyp_9212
      (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
    IsCompositum (algebraMap L E) (algebraMap L K) (algebraMap E h_eq_hyp_9212) φ ∧
      (∀ x : h_eq_hyp_9212, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
        x = ∑ i, algebraMap E h_eq_hyp_9212 (e i) * φ (y i)) ∧
      AlgebraicIndependent E (φ ∘ u) ∧
      FiniteDimensional (IntermediateField.adjoin E (Set.range (φ ∘ u))) h_eq_hyp_9212 ∧
      Module.finrank (IntermediateField.adjoin E (Set.range (φ ∘ u))) h_eq_hyp_9212 ≤ δ

def AbelianHeightsNs414 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g m : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (h : MvPolynomial (Fin g) L) (b : Fin m → K)
    (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (u₀ : Fin g → L),
    AlgebraicIndependent L u → (∀ d, w.valuation L (h.coeff d) ≤ 1) →
    (∀ i, w.valuation L (u₀ i) ≤ 1) → w.valuation L (MvPolynomial.eval u₀ h) = 1 →
    (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
      ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0 ∧
      ((P k).map (MvPolynomial.eval u₀)).Splits) →
    ∃ ev : primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b →+* L,
      (∀ c : L, w.valuation L c ≤ 1 →
        ∀ hc : algebraMap L K c ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b, ev ⟨_, hc⟩ = c) ∧
      (∀ i (hi : u i ∈ primeSpectrumDef_60 w u (MvPolynomial.aeval u h) b), ev ⟨u i, hi⟩ = u₀ i) ∧
      ∀ r, w.valuation L (ev r) ≤ 1

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs1060
