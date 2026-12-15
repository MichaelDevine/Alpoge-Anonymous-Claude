import Proofs.CoreArithmetic.AllDegreesFormZmodEqMeasurablePart3

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def IsWittSubspaceExistsPred106 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop :=
  ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def IsFinrankExistsPred82 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, IsWittSubspaceExistsPred106 b g ∧ house (x - g) ≤ ε
def IsFinrankFinrankExistsPred (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop :=
  (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i =
      j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def IsMvpolyPolyInfPlaceIffPred (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤
      finrank ℚ F * D
def mvpolyPolyMvpolyDef_258 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def MatrixLinearTaylorNs6 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def IsMvpolyPolyExpLePred6 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def MatrixLinearTaylorNs2 {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure IsPresentation {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  mvpolyPolyDef_368 : ExpAbsStruct14 s Λ
  inf_place_exp_le_lem_6 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logDef_62 F + Real.log (finrankLogExpDef F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧
      IsFinrankFinrankExistsPred (fun i => value_2 s (c i)) G ∧
    ∀ i, PolynomialRingsNs1378 ℓ (c i) (2 * G)
end Defs

def InfPlaceFinrankLogStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ),
    8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F ≤ g →
  ∃ (s : Fin (zmod_eq_of_measurable_lem F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (zmod_eq_of_measurable_lem F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    IsFinrankFinrankExistsPred (fun i => value_2 s (c i)) ((2 * g) ^ zmod_eq_of_measurable_lem F * g) ∧
    ∀ i, PolynomialRingsNs1378 (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ zmod_eq_of_measurable_lem F * g))
def FinrankLogExpStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G D ε : ℝ), 1 ≤ G →
  IsFinrankFinrankExistsPred b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logDef_62 F + 5 ≤ D → 0 < ε → ε ≤
      Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, IsWittSubspaceExistsPred106 b g → IsFinrankExistsPred82 b ((s : F) * g) ε → IsMvpolyPolyInfPlaceIffPred g (Real.exp (7 * D)) ε D
def FinrankLogSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ),
    2 * logDef_62 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IsMvpolyPolyInfPlaceIffPred (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S,
      IsFinrankExistsPred82 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def ExpAbsStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 →
    house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * zmod_eq_of_measurable_lem F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExpDef_4 F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value_2 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ zmod_eq_of_measurable_lem F * (Real.exp A + 2)
def FinrankLogExpStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F)
    (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → IsFinrankFinrankExistsPred b G → a ≠ 0 → house (a : F) ≤ Real.exp A →
      logDef_62 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (zmod_eq_of_measurable_lem F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (zmod_eq_of_measurable_lem F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i,
        value_2 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * zmod_eq_of_measurable_lem F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * zmod_eq_of_measurable_lem F * A) * (1 + house ((a * x : 𝓞 F) : F))
def IsMatrixAbsSumExistsPred : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ,
      M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧
      ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def IsMvpolyPolyIdealEqPred26 : Prop := InfPlaceFinrankLogStruct6 → FinrankLogExpStruct4 → FinrankLogSumStruct → ExpAbsStruct8 →
    FinrankLogExpStruct2 →
  IsMatrixAbsSumExistsPred → MatrixExpStruct

def primePrimeDef {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) :
    Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def ExpStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, MatrixLinearTaylorNs2 ℓ k P B → IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', MatrixLinearTaylorNs2 (r := r) ℓ k P B → MatrixLinearTaylorNs2 ℓ k' P' B' →
      MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, PolynomialRingsNs1378 ℓ c B → ∃ P, MatrixLinearTaylorNs2 ℓ 1 P B ∧ aeval s P = value_2 s c
def ExpAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F)
    (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), ExpAbsStruct14 s Λ → (∀ i, s' (e i) = s i + v i) →
      1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) →
      ExpAbsStruct14 s' (10 * Λ + 5)
def FinrankExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
    IsPresentation s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value_2 s c = x ∧ PolynomialRingsNs1378 ℓ c
      (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def MvpolyPolyIdealStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ),
  IsPresentation s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) =
      primePrimeDef s ∧
    ∀ j, MatrixLinearTaylorNs2 ℓ 2 (κ j) (Real.exp (8 * Λ))
def MvpolyPolyIdealStruct62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ : ℝ) (δ : 𝓞 F),
  IsPresentation s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧
      MatrixLinearTaylorNs2 ℓ 4 P (Real.exp (40 * Λ))
def MvpolyPolySurjStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F),
  Function.Surjective (value_2 s) → (∀ i, ∃ P,
      MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C (δ ^ m ^ 3) * η)
def IsMvpolyPolyIdealExistsPred28 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ),
    M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ,
      Ideal.span (Set.range g) = M
def MvpolyPolyIdealStruct76 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value_2 s) → M.IsMaximal →
      primePrimeDef s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ primePrimeDef s) ∧ ∃ t ∉ M, ∀ P ∈ primePrimeDef s,
      t * P ∈ Ideal.span (Set.range f)
def MvpolyPolySurjStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value_2 s) → (∀ i, ∃ P,
      MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s P) 0 → P ∈ primePrimeDef s ^ a
def ExpStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  1 ≤ B → ∀ P, MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s P) 0 → IsMvpolyPolyExpLePred6 ℓ (a + 1) (mvpolyPolyMvpolyDef_258 s P) B →
    ∃ P', MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s P') (mvpolyPolyMvpolyDef_258 s P) ∧
        MatrixLinearTaylorNs2 ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def ExpStruct22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ η, IsMvpolyPolyExpLePred6 ℓ m η B → ∃ P, IsMvpolyPolyExpLePred6 ℓ m (η - mvpolyPolyMvpolyDef_258 s P) (Real.exp (10 * m * Λ)) ∧
    MatrixLinearTaylorNs2 ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) * B + Real.exp (3 * m * Λ))
def ExpStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ P, IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) B → ∃ P', MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P') (mvpolyPolyMvpolyDef_258 s P) ∧
    MatrixLinearTaylorNs2 ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) * B + Real.exp (200 * m ^ 3 * Λ))
def MvpolyPolySurjStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 →
    ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExpDef_4 F * house (δ : F) ^ 2 ∧
      ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value_2 s) → (∀ i, ∃ P,
        MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

def mvpolyPolyIdealDef_196 (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.Ico 1 m).biUnion fun k => Finset.finsuppAntidiag Finset.univ k
def low (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) :=
  Ideal.span (Set.range X) ^ m
def expSuppCoeffDef {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : ℝ :=
  ∑ μ ∈ η.support, house (η.coeff μ) * Real.exp (ℓ * μ.degree)
def IsDegLtPred2 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  μ.degree - μ i₁ < ν.degree - ν i₁ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ μ i₂ < ν i₂)
def IsMvpolyPolyDegLtPred4 {r : ℕ} (i₁ i₂ : Fin r) (ν μ : Fin r →₀ ℕ) : Prop :=
  IsDegLtPred2 i₁ i₂ ν μ ∨ (ν.degree - ν i₁ = μ.degree - μ i₁ ∧ ν i₂ = μ i₂ ∧ ν i₁ < μ i₁)
def mvpolyPolyMvpolyDef_194 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (i : Fin r) :
    MvPolynomial (Fin r) R := aeval (fun j => X j - C (a j) * X i₁) (X i + h i)
def IsMvpolyPolyMvpolyEqZeroPred2 {R : Type} [CommRing R] {r : ℕ} (m : ℕ)
    (Φ G : Fin r → MvPolynomial (Fin r) R) : Prop :=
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
def DyadicSignedPlaquetteExpansion.mvpoly_poly_ideal_eq_zero_lem_10 {s : Fin r → 𝓞 F} {m : ℕ} {i₁ i₂ : Fin r} {β A : ℝ}
    (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A) (i : Fin r) :
    MvPolynomial (Fin r) F := map (algebraMap (𝓞 F) F) (mvpolyPolyMvpolyDef_194 i₁ N.a N.h i)
def PolynomialRingsRepresentsNs {R : Type} [CommRing R] (m : ℕ) (i₁ i₂ : Fin r)
    (G Γ : Fin r → MvPolynomial (Fin r) R) : Prop :=
  Γ i₁ - G i₁ ∈ Ideal.span (G '' {i₁}ᶜ) ⊔ low R r m ∧
      Γ i₂ - G i₂ ∈ Ideal.span (G '' {i₁}ᶜ) ^ 2 ⊔ low R r m ∧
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
  shift : ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ N : ℤ, ∃ P, P ∈ primePrimeDef s ∧ (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff μ =
      N * step μ ∧
    (∀ ν ∈ mvpolyPolyIdealDef_196 r m, rank μ < rank ν → (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff ν = 0) ∧
    MatrixLinearTaylorNs2 ℓ k P (|(N : ℝ)| * Real.exp (wt μ) + Real.exp H)
  total : ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * (wt μ - ℓ * μ.degree) ≤ E
end Data

def MvpolyPolyExpStruct12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (γ : 𝓞 F)
  (β A : ℝ), 2 ≤ m → i₁ ≠ i₂ → γ ≠ 0 → (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P,
      MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C γ * η)) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)) →
  finrankExpDef_4 F * house (γ : F) ≤ Real.exp β → β ≤ A → Nonempty (DyadicSignedPlaquetteExpansion s m i₁ i₂ β A)
def MvpolyPolyStruct324 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ : Fin r) (a : Fin r → R)
  (h : Fin r → MvPolynomial (Fin r) R), a i₁ = 0 → (∀ i, MatrixLinearTaylorNs6 2 (h i) 0) → ∃ Φ,
      IsMvpolyPolyMvpolyEqZeroPred2 m Φ (mvpolyPolyMvpolyDef_194 i₁ a h)
def MvpolyPolyIdealStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β → ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ x : Fin r → MvPolynomial (Fin r) F, (∀ i, expSuppCoeffDef ℓ (x i) ≤ 2 * Real.exp (ℓ - A) ∧
      constantCoeff (x i) = 0 ∧
      X i - C ((N.a i : 𝓞 F) : F) * X i₁ - x i ∈ Ideal.span (N.mvpoly_poly_ideal_eq_zero_lem_10 '' {i₁}ᶜ) ⊔ low F r m) ∧
    C ((N.a i₂ : 𝓞 F) : F) * x i₁ + x i₂ = X i₂ ∧
    ∀ i, i ≠ i₁ → x i + aeval x (map (algebraMap (𝓞 F) F) (N.h i)) ∈ low F r m
def ExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ)
    (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r)
  (ℓ β A : ℝ) (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A), i₁ ≠ i₂ → 0 ≤ ℓ → 0 ≤ β →
      ℓ + 3 * β + 3 * m * (r + 3) ≤ A →
  ∃ Γ, PolynomialRingsRepresentsNs m i₁ i₂ N.mvpoly_poly_ideal_eq_zero_lem_10 Γ ∧ expSuppCoeffDef ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A) ∧ expSuppCoeffDef ℓ (Γ i₂) ≤
      8 * Real.exp (ℓ + A) ∧
    ∀ i, i ≠ i₂ → expSuppCoeffDef ℓ (Γ i) ≤ 8 * Real.exp ℓ
def MvpolyPolyCoeffStruct12 : Prop := ∀ (R : Type) [CommRing R] (r m : ℕ) (i₁ i₂ : Fin r)
    (Φ G Γ : Fin r → MvPolynomial (Fin r) R),
  i₁ ≠ i₂ → IsMvpolyPolyMvpolyEqZeroPred2 m Φ G → PolynomialRingsRepresentsNs m i₁ i₂ G Γ → ∀ μ ν : Fin r →₀ ℕ, ν.degree < m →
      ¬ IsDegLtPred2 i₁ i₂ ν μ →
    (aeval Φ (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0
def MvpolyPolyExpStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ β A : ℝ)
  (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A) (Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)) (γ : 𝓞 F), i₁ ≠ i₂ → 0 ≤
      ℓ → 0 ≤ β →
  ℓ + 3 * β + 3 * m * (r + 3) ≤ A → IsMvpolyPolyMvpolyEqZeroPred2 m Φ (mvpolyPolyMvpolyDef_194 i₁ N.a N.h) → γ ≠ 0 →
  (∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C γ * η)) →
      finrankExpDef_4 F * house (γ : F) ≤ Real.exp β →
  ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ M : ℤ, ∃ P, P ∈ primePrimeDef s ∧
    (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff μ = M * (if μ.degree = μ i₁ then γ else 1) ∧
    (∀ ν ∈ mvpolyPolyIdealDef_196 r m, ν ≠ μ → ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → (aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff ν = 0) ∧
    IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) (|(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) * 8 ^ m *
      Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) + Real.exp (6 * m ^ 2 * A))
def IsCardDegSumExistsPred : Prop := ∀ (r m : ℕ) (i₁ i₂ : Fin r),
    (∃ rank : (Fin r →₀ ℕ) → ℕ, Set.InjOn rank (mvpolyPolyIdealDef_196 r m) ∧
    ∀ μ ∈ mvpolyPolyIdealDef_196 r m, ∀ ν ∈ mvpolyPolyIdealDef_196 r m, IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → rank ν < rank μ) ∧
  ∑ μ ∈ mvpolyPolyIdealDef_196 r m, ((m : ℝ) - μ.degree) * ((μ i₁ : ℝ) - μ i₂) = 0 ∧ (mvpolyPolyIdealDef_196 r m).card ≤ (r + 1) ^ m ∧
  ((mvpolyPolyIdealDef_196 r m).filter fun μ => μ.degree = μ i₁).card ≤ m
def MvpolyPolyExpStruct10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F)
    (i₁ i₂ : Fin r) (ℓ Λ : ℝ)
  (δ : 𝓞 F), IsPresentation s ℓ Λ → i₁ ≠ i₂ → δ ≠ 0 → house (δ : F) ≤ Real.exp (logDef_62 F) →
  (∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  (∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)) →
  Nonempty (CoeffMvpolyPolyStruct s m (4 * m) ℓ (500 * (m + 1) ^ 5 * (Λ + zmod_eq_of_measurable_lem F))
    (m ^ 5 * logDef_62 F + 40 * m ^ 4 * (r + zmod_eq_of_measurable_lem F) * (r + 1) ^ m))
def WittSubspaceStruct246 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m k k' : ℕ) (s : Fin r → 𝓞 F)
    (ℓ H E : ℝ), m ≤ k → k' ≤ k →
  0 ≤ ℓ → ℓ * m ≤ H → Nonempty (CoeffMvpolyPolyStruct s m k' ℓ H E) →
  Nonempty (MatrixDetStruct22 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) m ℓ H E)
def LogExpAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (K : ℕ) (θ : 𝓞 F),
  house (θ : F) ≤ Real.exp (3 * logDef_62 F) →
      ∃ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ i₂ : Fin r) (v : ℤ) (ℓ : ℝ),
    r ≤ 9 * zmod_eq_of_measurable_lem F ∧ i₁ ≠ i₂ ∧ s i₁ = θ + v ∧ (∀ i (u : ℤ), |u| ≤ K → s i ≠ u) ∧
    IsPresentation s ℓ (2 * 10 ^ 6 * zmod_eq_of_measurable_lem F ^ 2 * (logDef_62 F + Real.log (K + 1)))

def IsWittSubspaceEqPred494 : Prop := MatrixExpStruct → InfPlaceFinrankLogStruct6 → ExpAbsStruct →
    LogExpAbsStruct
def IsWittSubspaceEqPred908 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4
def IsWittSubspaceEqPred378 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct62
def IsWittSubspaceEqPred116 : Prop := IsMvpolyPolyIdealExistsPred28 → MvpolyPolyIdealStruct76
def IsWittSubspaceEqPred1040 : Prop := MvpolyPolyIdealStruct76 → MvpolyPolySurjStruct6
def IsWittSubspaceEqPred1416 : Prop := ExpStruct24 → FinrankExpStruct → MvpolyPolyIdealStruct4 → MvpolyPolyIdealStruct62 →
    MvpolyPolySurjStruct6 → ExpStruct14
def IsWittSubspaceEqPred1346 : Prop := ExpStruct24 → ExpStruct22
def IsWittSubspaceEqPred420 : Prop := ExpStruct24 → ExpStruct14 → ExpStruct22 → ExpStruct6
def IsWittSubspaceEqPred1492 : Prop := MvpolyPolyIdealStruct24 → ExpStruct
def IsWittSubspaceEqPred1258 : Prop := ExpStruct → MvpolyPolyCoeffStruct12 → MvpolyPolyExpStruct4
def IsWittSubspaceEqPred216 : Prop := MvpolyPolySurjStruct2 → ExpStruct6 → MvpolyPolyExpStruct12 → MvpolyPolyStruct324 →
    MvpolyPolyExpStruct4 → IsCardDegSumExistsPred →
  MvpolyPolyExpStruct10
def IsWittSubspaceEqPred842 : Prop := LogExpAbsStruct → FinrankExpStruct → MvpolyPolyIdealStruct62 →
    MvpolyPolySurjStruct → MvpolyPolyExpStruct10 →
  WittSubspaceStruct246 → CoreArithmeticStruct464

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

def ExpStruct34 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-discrFinrankLogDef_4 F) ≤ house x

def IdealExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-discrFinrankLogDef_4 F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def IsWittSubspaceEqPred1304 : Prop := ExpStruct34 → IdealExpStruct

def FinrankNcardAbsStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExpDef_4 F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def FinrankCardStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), IsFinrankFinrankExistsPred b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, IsWittSubspaceExistsPred106 b t) ∧
    ∀ g, IsWittSubspaceExistsPred106 b g → ∃ t ∈ T, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (g - t)

def InfPlaceIdealNormIdealStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def CardNcardAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, IsWittSubspaceExistsPred106 b l → ∃ t ∈ T, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ IsFinrankExistsPred82 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def IsWittSubspaceEqPred400 : Prop := FinrankNcardAbsStruct2 → FinrankCardStruct6 → InfPlaceIdealNormIdealStruct24 →
  CardNcardAbsStruct → IdealExpStruct → FinrankLogExpStruct4

end Arithmetic2.AllDegreesForm

end

namespace Arithmetic2.AllDegreesForm

def IsLinIndepSubmoduleMatrixExistsPred : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ),
  ∃ (n : ℕ) (b : Fin n → Fin N → ℤ),
  LinearIndependent ℝ (fun i j => (b i j : ℝ)) ∧ (∀ i, M.mulVec (b i) = 0) ∧
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → k ∈ Submodule.span ℤ (Set.range b)) ∧
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) →
    x ∈ Submodule.span ℝ (Set.range fun i j => (b i j : ℝ))

def IsMatrixSumExistsPred4 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (y : Fin N → ℝ),
  (∀ k : Fin N → ℤ, M.mulVec k = 0 → ∃ m : ℤ, ∑ j, y j * k j = m) →
  ∃ ξ : Fin N → ℤ, ∀ k : Fin N → ℤ, M.mulVec k = 0 → ∑ j, y j * k j = ∑ j, ((ξ j * k j : ℤ) : ℝ)

def IsMatrixSumExistsPred10 : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (z : Fin N → ℝ),
  (∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∑ j, z j * x j = 0) →
  ∃ y : Fin d → ℝ, ∀ j, z j = ∑ i, y i * M i j

def IsMatrixLinearEqPred398 : Prop := IsLinIndepSubmoduleMatrixExistsPred → IsMatrixSumExistsPred4 → IsMatrixSumExistsPred10 →
  IsMatrixAbsSumExistsPred

end Arithmetic2.AllDegreesForm

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

def IdealFinrankSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)), FinrankExpStruct2 F ω → ∃ ω' : Fin (finrank ℚ F) → F,
    (∀ j k, Algebra.trace ℚ F (ω' k * ((ω j : 𝓞 F) : F)) = if j = k then 1 else 0) ∧
    ∑ j, ((ω j : 𝓞 F) : F) * ω' j = 1 ∧
    (∀ (x : 𝓞 F) k, (x : F) * ω' k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * ω' j) ∧
    (∀ j, house (ω' j) ≤ 2 * finrankLogExpDef F) ∧
    ∀ δ ∈ differentIdeal ℤ (𝓞 F), ∀ j, ∃ z : 𝓞 F, (z : F) = (δ : F) * ω' j

def MvpolyPolySumStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r n : ℕ)
  (s : Fin r → 𝓞 F) (i : Fin r) (t : Fin n → Fin n → ℤ) (ω L : Fin n → MvPolynomial (Fin r) ℤ)
  (δ : 𝓞 F), (∀ j, s i * aeval s (ω j) = ∑ k, (t j k : 𝓞 F) * aeval s (ω k)) →
  (∀ k, s i * aeval s (L k) = ∑ j, (t j k : 𝓞 F) * aeval s (L j)) →
  ∑ j, aeval s (ω j) * aeval s (L j) = δ →
  MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j))
    (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))

def IsMvpolyPolyExpLePred : Prop := ∀ (r k k' : ℕ) (ℓ B B' : ℝ),
  MatrixLinearTaylorNs2 ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 ∧
  (∀ i : Fin r, MatrixLinearTaylorNs2 ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ)) ∧
  (∀ P Q : MvPolynomial (Fin r) ℤ, MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k Q B' →
    MatrixLinearTaylorNs2 ℓ k (P + Q) (B + B')) ∧
  (∀ (P : MvPolynomial (Fin r) ℤ) (n : ℤ), MatrixLinearTaylorNs2 ℓ k P B →
    MatrixLinearTaylorNs2 ℓ k (C n * P) (|(n : ℝ)| * B)) ∧
  ∀ P : MvPolynomial (Fin r) ℤ, k ≤ k' → B ≤ B' → MatrixLinearTaylorNs2 ℓ k P B → MatrixLinearTaylorNs2 ℓ k' P B'

def IsPolynomialRingsEqPred242 : Prop :=
  IdealFinrankSumStruct → MvpolyPolySumStruct4 → IsMvpolyPolyExpLePred → IsWittSubspaceEqPred378

end Arithmetic2.AllDegreesForm

end
