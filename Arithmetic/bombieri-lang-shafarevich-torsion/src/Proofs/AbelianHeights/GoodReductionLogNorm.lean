import Proofs.CoreArithmetic.CoreArithmeticUnitPart38

namespace Arithmetic2.GoodReduction

open NumberField IsDedekindDomain Module Polynomial Real AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {S : Finset (HeightOneSpectrum (𝓞 F))} {ε : ℝ} {A m n : ℕ} {f : F[X]}

noncomputable def logNorm (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def IsAbelianHeightsEqZeroPred20 (D : ℕ) (ε : ℝ) (A : ℕ) : Prop := 0 ≤ ε ∧ ε ≤ A ∧ ∀ d ≤ D, ArtinGaloisNs1958 d ε A

def abelianHeightsDef_190 (N : ℕ) : ℕ := 2 * (N ^ N) ^ 2 * (N ^ N + 1)

noncomputable def discrFinrankAbsDef (F : Type) [Field F] [NumberField F] (D : ℕ) (ε : ℝ) (A : ℕ) (N : ℝ) : ℝ :=
  (1 + ε) * N + A * (1 + abelianHeightsDef_190 D * (log |(discr F : ℝ)| + finrank ℚ F * N))

def abelianHeightsDef_704 (m n D A : ℕ) : ℕ :=
  (2 * n + 2 * m * D) * (2 + A + A * abelianHeightsDef_190 D * D) + m * D ^ 2 * (D + 2 + 2 * D * abelianHeightsDef_190 D)

def primeSpectrumDef_40 (m n d A : ℕ) : ℕ := 2 ^ n * (n * abelianHeightsDef_704 m n (m * n.factorial * d) A + 1)

def IsSeparableCoeffNatDegExistsPred2 (n : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (a b c d u : F) (g : (v.valuation F).valuationSubring[X]), a * d - b * c ≠ 0 ∧
    g.map (ValuationSubring.subtype _) =
      C u * ∑ i ∈ Finset.range (n + 1), C (f.coeff i) * (C a * X + C b) ^ i * (C c * X + C d) ^ (n - i) ∧
    (g.map (IsLocalRing.residue _)).Separable ∧ n ≤ (g.map (IsLocalRing.residue _)).natDegree + 1

noncomputable def mvpolyPolyDegDef (m : ℕ) (f : F[X]) (t c : F) : F[X] :=
  C (t ^ (m * f.natDegree))⁻¹ * f.comp (C (t ^ m) * X + C c)

def IsPrimeSpectrumDiscrCoeffExistsPred (m : ℕ) (f : F[X]) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ t c, t ≠ 0 ∧ (∀ i, v.valuation F ((mvpolyPolyDegDef m f t c).coeff i) ≤ 1) ∧
    v.valuation F (mvpolyPolyDegDef m f t c).discr = 1

def IsValPrimeSpectrumExistsPred (W : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, (∀ a ∈ [(C • W).a₁, (C • W).a₂, (C • W).a₃, (C • W).a₄, (C • W).a₆],
    v.valuation F a ≤ 1) ∧ v.valuation F (C • W).Δ = 1

def PrimeSpectrumFinrankInjStruct : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (n : ℕ) (f : F[X]) (ε : ℝ) (A : ℕ) (x : Fin 4 → K),
  IsAbelianHeightsEqZeroPred20 (n ^ 4 * finrank ℚ F) ε A → f.natDegree ≤ n → (∀ v ∉ S, IsSeparableCoeffNatDegExistsPred2 n f v) → Function.Injective x →
  (∀ i, aeval (x i) f = 0) → ht ((x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))) ≤
    discrFinrankAbsDef F (n ^ 4 * finrank ℚ F) ε A (logNorm S)

def PrimeSpectrumDiscrFinrankStruct2 (B : ℕ → ℕ → ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (f : F[X]), P (f.natDegree.factorial * finrank ℚ F) → m ≠ 0 →
  f.Monic → (∀ v ∉ S, IsPrimeSpectrumDiscrCoeffExistsPred m f v) → ∃ t c, t ≠ 0 ∧ ∀ i, ht ((mvpolyPolyDegDef m f t c).coeff i) ≤
    B m f.natDegree (finrank ℚ F) * (1 + logNorm S + log |(discr F : ℝ)|)

def PrimeSpectrumDiscrFinrankStruct4 (B : ℕ → ℕ) (P : ℕ → Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), P (6 * finrank ℚ F) →
  (∀ v ∉ S, IsValPrimeSpectrumExistsPred W v) → ∃ C : WeierstrassCurve.VariableChange F, (C • W).a₁ = 0 ∧ (C • W).a₃ = 0 ∧
    ∀ a ∈ [(C • W).a₂, (C • W).a₄, (C • W).a₆],
      ht a ≤ B (finrank ℚ F) * (1 + logNorm S + log |(discr F : ℝ)|)

def PolyPrimeSpectrumDiscrStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (W : WeierstrassCurve F) [W.IsElliptic] (ε : ℝ) (A : ℕ),
  (IsAbelianHeightsEqZeroPred20 (6 * finrank ℚ F) ε A → (∀ v ∉ S, IsValPrimeSpectrumExistsPred W v) →
    ht W.j ≤ 6 * discrFinrankAbsDef F (6 * finrank ℚ F) ε A (logNorm S + log 2) + 10) ∧
  (IsAbelianHeightsEqZeroPred20 (finrank ℚ F) ε A → W.twoTorsionPolynomial.toPoly.Splits → (∀ v ∉ S, v.valuation F W.j ≤ 1) →
    ht W.j ≤ 6 * ((1 + ε) * (logNorm S + log 2) + A * (1 + log |(discr F : ℝ)|)) + 10)

def IsComputableEqPred : Prop := PrimeSpectrumFinrankInjStruct ∧ PolyPrimeSpectrumDiscrStruct ∧
  (∀ ε A, PrimeSpectrumDiscrFinrankStruct2 (primeSpectrumDef_40 · · · A) (IsAbelianHeightsEqZeroPred20 · ε A) ∧
    PrimeSpectrumDiscrFinrankStruct4 (2 * primeSpectrumDef_40 2 3 · A) (IsAbelianHeightsEqZeroPred20 · ε A)) ∧
  (IsComputableExistsPred154 → ∃ B : ℕ → ℕ, Computable B ∧ PrimeSpectrumDiscrFinrankStruct2 (fun m n d => B (m + n + d)) (fun _ => True) ∧
    PrimeSpectrumDiscrFinrankStruct4 B fun _ => True)

end Arithmetic2.GoodReduction
