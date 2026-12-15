module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

def coeffSumDef_4 {R : Type} [CommRing R] (n : ℕ) (f : R[X]) (x z : R) : R :=
  ∑ i ∈ Finset.range (n + 1), f.coeff i * x ^ i * z ^ (n - i)

noncomputable def artinGaloisDef_202 {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    (n : ℕ) (f : R[X]) : ℕ :=
  (f.rootSet K).ncard + if f.natDegree < n then 1 else 0

def IsLogAbsExistsPred8 : Prop :=
  ∃ c : ℝ, ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def IsLogCoeffNatDegExistsPred : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 ℂ n f →
    ∀ (H : ℝ) (m x y : ℤ), (∀ i, |(f.coeff i : ℝ)| ≤ H) → m ≠ 0 → coeffSumDef_4 n f x y = m →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤ c * Real.log (max (max H |(m : ℝ)|) 2)

def IsLogPrimeCoprimeExistsPred10 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c : ℝ, ∀ f : ℤ[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 ℂ n f →
    ∀ (H : ℝ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ m u x y : ℤ, (∀ i, |(f.coeff i : ℝ)| ≤ H) →
      m ≠ 0 → u ≠ 0 → (∀ p ∈ u.natAbs.primeFactors, p ∈ S) → IsCoprime x y →
      coeffSumDef_4 n f x y = m * u →
      Real.log (max |(x : ℝ)| |(y : ℝ)|) ≤
        c * (Real.log (max (max H |(m : ℝ)|) 2) + ∑ p ∈ S, Real.log p)

def IsNcardAbsExistsPred2 : Prop :=
  ∀ f : ℤ[X], 2 ≤ (f.rootSet ℂ).ncard →
    ∃ c : ℕ, ∀ (x y : ℤ) (m : ℕ), 2 ≤ |y| → f.eval x = y ^ m → m ≤ c

def IsArtinGaloisEqPred2200 : Prop := Uniform2 → IsLogAbsExistsPred8

def IsArtinGaloisEqPred1394 : Prop := Uniform2 → IsLogCoeffNatDegExistsPred

def IsArtinGaloisEqPred2056 : Prop := Uniform2 → IsLogPrimeCoprimeExistsPred10

def IsPrimeSpectrumEqPred10 : Prop := Uniform2 → IsNcardAbsExistsPred2

section Field

variable {F : Type} [Field F] [NumberField F]

noncomputable def primeSpectrumIdealNormIdealDef_10 (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F

def WittSubspaceNs1100 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  ∀ v ∉ S, v.valuation F x ≤ 1

def AbelianHeightsNs324 (S : Finset (HeightOneSpectrum (𝓞 F))) (x : F) : Prop :=
  x ≠ 0 ∧ ∀ v ∉ S, v.valuation F x = 1

def AbelianHeightsNs528 (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F) : Prop :=
  ∀ v ∉ S, ∃ w : F, w ≠ 0 ∧ v.valuation F (z / w ^ r) = 1

def IsValPrimeSpectrumEqPred (S : Finset (HeightOneSpectrum (𝓞 F))) (x y z : F) : Prop :=
  ∀ v ∉ S, v.valuation F x = 1 ∨ v.valuation F y = 1 ∨ v.valuation F z = 1

noncomputable def coeffNatDegSumDef_6 (f : F[X]) : ℝ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i)

end Field

def PrimeSpectrumDiscrFinrankStruct16 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b u v : F), a ≠ 0 → b ≠ 0 →
      AbelianHeightsNs324 S u → AbelianHeightsNs324 S v → a * u + b * v = 1 →
      ht u ≤ c * (1 + ht a + ht b + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def IsArtinGaloisExistsPred178 : Prop := ∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct16 d c

def IsArtinGaloisEqPred1490 : Prop := IsAbelianHeightsExistsPred262 1 → IsArtinGaloisExistsPred178

def PrimeSpectrumDiscrFinrankStruct18 (d k : ℕ) (M : Set ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.Monic → f.natDegree = k → Squarefree f → (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (x y : F), m ∈ M →
      WittSubspaceNs1100 S x → WittSubspaceNs1100 S y → y ^ m = f.eval x →
      ht x ≤ c * (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def Superelliptic : Prop :=
  (∀ d k, 2 ≤ k → ∃ c, PrimeSpectrumDiscrFinrankStruct18 d k {m | 3 ≤ m} c) ∧
    (∀ d k, 3 ≤ k → ∃ c, PrimeSpectrumDiscrFinrankStruct18 d k {2} c)

def IsArtinGaloisEqPred812 : Prop := Uniform2 → Superelliptic

def PrimeSpectrumDiscrFinrankStruct6 (d n : ℕ) (ε c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (μ w x z : F), μ ≠ 0 → AbelianHeightsNs324 S w → z ≠ 0 →
      WittSubspaceNs1100 S x → WittSubspaceNs1100 S z → coeffSumDef_4 n f x z = μ * w →
      ht (x / z) ≤ (1 + ε) * (primeSpectrumIdealNormIdealDef_10 S + ht μ) +
        c * (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)|)

def IsArtinGaloisExistsPred148 : Prop := ∀ d n : ℕ, ∀ ε : ℝ, 3 ≤ n → 0 < ε → ∃ c, PrimeSpectrumDiscrFinrankStruct6 d n ε c

def IsArtinGaloisEqPred34 : Prop := Uniform2 → IsArtinGaloisExistsPred148

def PrimeSpectrumFinrankStruct (d : ℕ) (K : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a b c x y z : F) (p q r : ℕ),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → x ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < p → 0 < q → 0 < r →
      (1 : ℝ) / p + 1 / q + 1 / r < 1 →
      WittSubspaceNs1100 S x → WittSubspaceNs1100 S y → WittSubspaceNs1100 S z → IsValPrimeSpectrumEqPred S x y z →
      a * x ^ p + b * y ^ q = c * z ^ r →
      ht (a * x ^ p / (c * z ^ r)) ≤
        K * (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def IsArtinGaloisExistsPred292 : Prop := ∀ d, ∃ K, PrimeSpectrumFinrankStruct d K

def IsArtinGaloisEqPred1920 : Prop := IsAbelianHeightsExistsPred262 (1 / 50) → IsArtinGaloisExistsPred292

def PrimeSpectrumDiscrLogStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (r : ℕ) (z : F),
    1 ≤ r → z ≠ 0 → AbelianHeightsNs528 S r z →
    ∃ k e : F, e ≠ 0 ∧ z = k * e ^ r ∧ IsIntegral ℤ k ∧
      ht k ≤ ((r : ℝ) - 1) * primeSpectrumIdealNormIdealDef_10 S + 2 * r * (1 + Real.log |(discr F : ℝ)|)

def DiscrFinrankLogStruct48 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (ρ : L),
    IntermediateField.adjoin F ({ρ} : Set L) = ⊤ →
    Real.log |(discr L : ℝ)| ≤ finrank F L * Real.log |(discr F : ℝ)| +
      2 * finrank ℚ F * (finrank F L : ℝ) ^ 2 * ((finrank ℚ F * finrank F L + 1) * ht ρ + 1)

def IsAbsEqPred6 : Prop := ∀ (d : ℕ) (A : ℝ), ArtinGaloisNs1958 d 1 A → PrimeSpectrumDiscrFinrankStruct16 d (|A| + 5)

def PrimeSpectrumDiscrFinrankStruct10 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (a e₁ e₂ e₃ x y : F), a ≠ 0 →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      WittSubspaceNs1100 S x → WittSubspaceNs1100 S y → y ^ 2 = a * ((x - e₁) * (x - e₂) * (x - e₃)) →
      ht x ≤ c * (1 + ht a + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def PrimeSpectrumDiscrFinrankStruct8 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (e₁ e₂ e₃ x α₁ α₂ α₃ : F),
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → IsIntegral ℤ e₃ → e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ →
      WittSubspaceNs1100 S α₁ → WittSubspaceNs1100 S α₂ → WittSubspaceNs1100 S α₃ →
      α₁ ^ 2 = x - e₁ → α₂ ^ 2 = x - e₂ → α₃ ^ 2 = x - e₃ →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def IsArtinGaloisExistsPred82 : Prop := IsArtinGaloisExistsPred178 → ∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct8 d c

def IsArtinGaloisExistsPred540 : Prop :=
  PrimeSpectrumDiscrLogStruct → DiscrFinrankLogStruct48 → (∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct8 d c) → ∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct10 d c

def IsArtinGaloisExistsPred266 : Prop :=
  PrimeSpectrumDiscrLogStruct → DiscrFinrankLogStruct48 → (∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct10 d c) →
    ∀ d k, 3 ≤ k → ∃ c, PrimeSpectrumDiscrFinrankStruct18 d k {2} c

def PrimeSpectrumDiscrFinrankStruct14 (d : ℕ) (c : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ) (e₁ e₂ x : F), 3 ≤ m →
      IsIntegral ℤ e₁ → IsIntegral ℤ e₂ → e₁ ≠ e₂ → WittSubspaceNs1100 S x → x ≠ e₁ → x ≠ e₂ →
      AbelianHeightsNs528 S m (x - e₁) → AbelianHeightsNs528 S m (x - e₂) →
      ht x ≤ c * (1 + ht e₁ + ht e₂ + Real.log |(discr F : ℝ)| + primeSpectrumIdealNormIdealDef_10 S)

def IsAbsEqPred36 : Prop := ∀ (d : ℕ) (A : ℝ), ArtinGaloisNs1958 d (1 / 4) A → PrimeSpectrumDiscrFinrankStruct14 d (20 * |A| + 100)

def IsAbsExistsPred334 : Prop :=
  DiscrFinrankLogStruct48 → (∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct14 d c) →
    ∀ d k, 2 ≤ k → ∃ c, PrimeSpectrumDiscrFinrankStruct18 d k {m | 3 ≤ m} c

def IsArtinGaloisEqPred90 : Prop := DiscrFinrankLogStruct48 → IsArtinGaloisEqPred34

def IsAbsEqPred52 : Prop := ∀ (d : ℕ) (A : ℝ), ArtinGaloisNs1958 d (1 / 50) A → PrimeSpectrumFinrankStruct d (1000 * |A| + 5000)

def IsArtinGaloisExistsPred260 : Prop := (∃ c, PrimeSpectrumDiscrFinrankStruct18 1 3 {2} c) → IsLogAbsExistsPred8

def IsArtinGaloisExistsPred112 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, PrimeSpectrumDiscrFinrankStruct6 1 n 1 c) → IsLogCoeffNatDegExistsPred

def IsArtinGaloisExistsPred190 : Prop := (∀ n : ℕ, 3 ≤ n → ∃ c, PrimeSpectrumDiscrFinrankStruct6 1 n 1 c) → IsLogPrimeCoprimeExistsPred10

def IsArtinGaloisExistsPred418 : Prop := DiscrFinrankLogStruct48 → (∀ d, ∃ c, PrimeSpectrumDiscrFinrankStruct14 d c) → IsNcardAbsExistsPred2

theorem artin_galois_eq_lem_6508 (h : IsAbsEqPred6) : IsArtinGaloisEqPred1490 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

theorem artin_galois_prop_lem_2360 (h1 : PrimeSpectrumDiscrLogStruct) (h2 : DiscrFinrankLogStruct48) (h3 : IsAbsEqPred6)
    (h3a : IsArtinGaloisExistsPred82) (h4 : IsArtinGaloisExistsPred540) (h5 : IsArtinGaloisExistsPred266)
    (core_arithmetic_eq_lem_23628 : IsAbsEqPred36) (h7 : IsAbsExistsPred334) : IsArtinGaloisEqPred812 := fun hU =>
  ⟨h7 h2 (fun d => by
      obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
      exact ⟨_, core_arithmetic_eq_lem_23628 d A hA⟩),
    h5 h1 h2 (h4 h1 h2 (h3a (artin_galois_eq_lem_6508 h3 (hU 1 one_pos))))⟩

theorem artin_galois_prop_lem_1586 (h1 : PrimeSpectrumDiscrLogStruct) (h2 : DiscrFinrankLogStruct48) (h3 : IsAbsEqPred6)
    (h3a : IsArtinGaloisExistsPred82) (h4 : IsArtinGaloisExistsPred540) (h5 : IsArtinGaloisExistsPred266)
    (core_arithmetic_eq_lem_23628 : IsAbsEqPred36) (h7 : IsAbsExistsPred334) (h_dvd_hyp_98 : IsArtinGaloisExistsPred260) :
    IsArtinGaloisEqPred2200 := fun hU =>
  h_dvd_hyp_98 ((artin_galois_prop_lem_2360 h1 h2 h3 h3a h4 h5 core_arithmetic_eq_lem_23628 h7 hU).2 1 3 le_rfl)

theorem artin_galois_prop_lem_1120 (h2 : DiscrFinrankLogStruct48) (h : IsArtinGaloisEqPred90) :
    IsArtinGaloisEqPred34 := h h2

theorem artin_galois_prop_lem_462 (h2 : DiscrFinrankLogStruct48) (h : IsArtinGaloisEqPred90) (hd : IsArtinGaloisExistsPred112) :
    IsArtinGaloisEqPred1394 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem artin_galois_prop_lem_696 (h2 : DiscrFinrankLogStruct48) (h : IsArtinGaloisEqPred90)
    (hd : IsArtinGaloisExistsPred190) : IsArtinGaloisEqPred2056 := fun hU => hd (fun n hn => h h2 hU 1 n 1 hn one_pos)

theorem artin_galois_prop_lem_2008 (h2 : DiscrFinrankLogStruct48) (core_arithmetic_eq_lem_23628 : IsAbsEqPred36)
    (hd : IsArtinGaloisExistsPred418) : IsPrimeSpectrumEqPred10 := fun hU => hd h2 (fun d => by
  obtain ⟨A, hA⟩ := hU (1 / 4) (by norm_num) d
  exact ⟨_, core_arithmetic_eq_lem_23628 d A hA⟩)

theorem artin_galois_eq_lem_7194 (h : IsAbsEqPred52) : IsArtinGaloisEqPred1920 := fun hU d => by
  obtain ⟨A, hA⟩ := hU d
  exact ⟨_, h d A hA⟩

end Corollaries
