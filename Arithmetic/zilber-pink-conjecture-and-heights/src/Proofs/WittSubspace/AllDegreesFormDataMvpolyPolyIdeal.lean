import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

def mvpolyPolyIdealDef_196 (r m : ℕ) : Finset (Fin r →₀ ℕ) := (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) := Ideal.span (Set.range X) ^ m
def expSuppCoeffDef {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def IsDegLtPred2 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def IsMvpolyPolyDegLtPred4 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  IsDegLtPred2 i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvpolyPolyMvpolyDef_194 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def IsMvpolyPolyMvpolyEqZeroPred2 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
  (∀ i, constantCoeff (Φ i) = 0 ∧ constantCoeff (G i) = 0) ∧
    ∀ η : MvPolynomial (Fin r) R, MatrixLinearTaylorNs6 m (aeval Φ (aeval G η)) η ∧ MatrixLinearTaylorNs6 m (aeval G (aeval Φ η)) η

section Data
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
structure DyadicSignedPlaquetteExpansion (s : Fin r → 𝓞 F) (m : ℕ) (i₁ i₂ : Fin r) (β A : ℝ) where
  a : Fin r → 𝓞 F
  h : Fin r → MvPolynomial (Fin r) (𝓞 F)
  first : a i₁ = 0 ∧ h i₁ = 0
  artin_galois_le_lem_954 : ∀ i, i ≠ i₂ → house ((a i : 𝓞 F) : F) ≤ Real.exp β
  inf_place_exp_le_fld : ∀ w : InfinitePlace F, Real.exp A ≤ w (a i₂) ∧ w (a i₂) ≤ 3 * Real.exp A
  tot_deg_lt_fld_2 : ∀ i, MatrixLinearTaylorNs6 2 (h i) 0 ∧ (h i).totalDegree < m
  h_le : ∀ i μ, house (((h i).coeff μ : 𝓞 F) : F) ≤ Real.exp β
  rel : ∀ i, i ≠ i₁ → ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (mvpolyPolyMvpolyDef_194 i₁ a h i)
def DyadicSignedPlaquetteExpansion.mvpoly_poly_ideal_eq_zero_lem_10 {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ} (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_194 i₁ N.a N.h i)
def PolynomialRingsRepresentsNs {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r) (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧ Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
    ∀ i, i ≠ i₁ → Γ i - G i ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ Ideal.span {G i₂} ⊔ low R r m
structure CoeffMvpolyPolyStruct (s : Fin r → 𝓞 F) (m k : ℕ) (ℓ H E : ℝ) where
  Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)
  inv : ∃ G, IsMvpolyPolyMvpolyEqZeroPred2 m Φ G
  rank : (Fin r →₀ ℕ) → ℕ
  rank_inj : Set.InjOn rank (mvpolyPolyIdealDef_196 r m)
  step : (Fin r →₀ ℕ) → 𝓞 F
  core_arithmetic_ne_lem_160 : ∀ μ, step μ ≠ 0 ∧ house ((step μ : 𝓞 F) : F) ≤ Real.exp H
  wt : (Fin r →₀ ℕ) → ℝ
  core_arithmetic_le_lem_4040 : ∀ μ ∈ mvpolyPolyIdealDef_196 r m, |wt μ| ≤ H
  shift : ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ N : ℤ, ∃ P, P ∈ primePrimeDef s ∧ (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff μ = N * step μ ∧
    (∀ ν ∈ mvpolyPolyIdealDef_196 r m, rank μ < rank ν → (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff ν = 0) ∧
    MatrixLinearTaylorNs2 ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def MvpolyPolyExpStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)) →
  finrankExpDef_4 F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (DyadicSignedPlaquetteExpansion s m i₁ i₂ β A)
def MvpolyPolyStruct324 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, MatrixLinearTaylorNs6 2 (h i) 0) → ∃ Φ, IsMvpolyPolyMvpolyEqZeroPred2 m Φ (mvpolyPolyMvpolyDef_194 i₁ a h)
def MvpolyPolyIdealStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, expSuppCoeffDef ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧ constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.mvpoly_poly_ideal_eq_zero_lem_10 '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def ExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, PolynomialRingsRepresentsNs m i₁ i₂ N.mvpoly_poly_ideal_eq_zero_lem_10 Γ ∧ expSuppCoeffDef ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ expSuppCoeffDef ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → expSuppCoeffDef ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MvpolyPolyCoeffStruct12 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r) (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → IsMvpolyPolyMvpolyEqZeroPred2 m Φ G → PolynomialRingsRepresentsNs m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m → ¬ IsDegLtPred2 i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def MvpolyPolyExpStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → IsMvpolyPolyMvpolyEqZeroPred2 m Φ (mvpolyPolyMvpolyDef_194 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C γ * η)) → finrankExpDef_4 F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ M : ℤ, ∃ P, P ∈ primePrimeDef s ∧
    (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ mvpolyPolyIdealDef_196 r m, ν ≠ μ → ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff ν = 0) ∧
    IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def IsCardDegSumExistsPred : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r), (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (mvpolyPolyIdealDef_196 r m) ∧
    ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ ν ∈ mvpolyPolyIdealDef_196 r m, IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (mvpolyPolyIdealDef_196 r m).card ≤ (r + 1) ^ m ∧
  ((mvpolyPolyIdealDef_196 r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def MvpolyPolyExpStruct10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), IsPresentation s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logDef_62 F) →
  (∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)) →
  Nonempty (CoeffMvpolyPolyStruct s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F))
    (m ^ 5 * logDef_62 F + 40 * m ^ 4 * (r + zmod_eq_of_measurable_lem F) * (r + 1) ^ m))
def WittSubspaceStruct246 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F) (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (CoeffMvpolyPolyStruct s m k' ℓ H E) →
  Nonempty (MatrixDetStruct22 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def LogExpAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_62 F) → ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * zmod_eq_of_measurable_lem F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * zmod_eq_of_measurable_lem F ^ 2 * (logDef_62 F + Real.log (K + 1)))

def IsWittSubspaceEqPred494 : Prop := MatrixExpStruct → InfPlaceFinrankLogStruct6 → ExpAbsStruct → LogExpAbsStruct
def IsWittSubspaceEqPred908 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4
def IsWittSubspaceEqPred378 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct62
def IsWittSubspaceEqPred116 : Prop := IsMvpolyPolyIdealExistsPred28 → MvpolyPolyIdealStruct76
def IsWittSubspaceEqPred1040 : Prop := MvpolyPolyIdealStruct76 → MvpolyPolySurjStruct6
def IsWittSubspaceEqPred1416 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4 → MvpolyPolyIdealStruct62 → MvpolyPolySurjStruct6 → ExpStruct14
def IsWittSubspaceEqPred1346 : Prop := ExpStruct24 → ExpStruct22
def IsWittSubspaceEqPred420 : Prop := ExpStruct24 → ExpStruct14 → ExpStruct22 → ExpStruct6
def IsWittSubspaceEqPred1492 : Prop := MvpolyPolyIdealStruct24 → ExpStruct
def IsWittSubspaceEqPred1258 : Prop := ExpStruct → MvpolyPolyCoeffStruct12 → MvpolyPolyExpStruct4
def IsWittSubspaceEqPred216 : Prop := MvpolyPolySurjStruct2 → ExpStruct6 → MvpolyPolyExpStruct12 → MvpolyPolyStruct324 → MvpolyPolyExpStruct4 → IsCardDegSumExistsPred →
  MvpolyPolyExpStruct10
def IsWittSubspaceEqPred842 : Prop := LogExpAbsStruct → FinrankExpStruct → MvpolyPolyIdealStruct62 → MvpolyPolySurjStruct → MvpolyPolyExpStruct10 →
  WittSubspaceStruct246 → CoreArithmeticStruct464

end Arithmetic2.AllDegreesForm
