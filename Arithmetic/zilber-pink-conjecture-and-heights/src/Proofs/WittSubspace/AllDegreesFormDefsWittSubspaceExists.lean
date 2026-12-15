import Proofs.CoreArithmetic.AllDegreesFormZmodEqMeasurable

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

section Defs
variable {F : Type} [Field F] [NumberField F]
def IsWittSubspaceExistsPred106 {ι : Type} (b : ι → 𝓞 F) (g : F) : Prop := ∀ i, ∃ m : ℤ, Algebra.trace ℚ F (g * (b i : F)) = m
def IsFinrankExistsPred82 {ι : Type} (b : ι → 𝓞 F) (x : F) (ε : ℝ) : Prop := ∃ g, IsWittSubspaceExistsPred106 b g ∧ house (x - g) ≤ ε
def IsFinrankFinrankExistsPred (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) : Prop := (∀ i, house ((b i : 𝓞 F) : F) ≤ 2 * G) ∧
  ∃ b' : Fin (finrank ℚ F) → F, (∀ i j, Algebra.trace ℚ F (b' i * (b j : F)) = if i = j then 1 else 0) ∧
    ∀ i, house (b' i) * G ≤ 4
def IsMvpolyPolyInfPlaceIffPred (g : F) (R ε D : ℝ) : Prop := ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
  (∀ s : 𝓞 F, s ∈ I ↔ IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
  Real.log (Ideal.absNorm I) + ∑ w : InfinitePlace F, w.mult * Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D
def mvpolyPolyMvpolyDef_258 {r : ℕ} (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : MvPolynomial (Fin r) (𝓞 F) :=
  aeval (fun i => C (s i) + X i) P
def MatrixLinearTaylorNs6 {R : Type} [CommRing R] {r : ℕ} (m : ℕ) (η η' : MvPolynomial (Fin r) R) : Prop := ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = η'.coeff μ
def IsMvpolyPolyExpLePred6 {r : ℕ} (ℓ : ℝ) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) (B : ℝ) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < m → house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) ≤ B
def MatrixLinearTaylorNs2 {r : ℕ} (ℓ : ℝ) (k : ℕ) (P : MvPolynomial (Fin r) ℤ) (B : ℝ) : Prop :=
  (∀ i, P.degreeOf i ≤ k) ∧ ∀ μ : Fin r →₀ ℕ, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B
structure IsPresentation {r : ℕ} (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) : Prop where
  mvpolyPolyDef_368 : ExpAbsStruct14 s Λ
  inf_place_exp_le_lem_6 : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ
  size : 0 ≤ ℓ ∧ ℓ * r ≤ Λ ∧ logDef_62 F + Real.log (finrankLogExpDef F) + r ≤ Λ
  frame : ∃ (c : Fin (finrank ℚ F) → Finset (Fin r) → ℤ) (G : ℝ), 0 < G ∧ IsFinrankFinrankExistsPred (fun i => value_2 s (c i)) G ∧
    ∀ i, PolynomialRingsNs1378 ℓ (c i) (2 * G)
end Defs

def InfPlaceFinrankLogStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F ≤ g →
  ∃ (s : Fin (zmod_eq_of_measurable_lem F + 1) → 𝓞 F) (c : Fin (finrank ℚ F) → Finset (Fin (zmod_eq_of_measurable_lem F + 1)) → ℤ),
    (∀ i, house ((s i : 𝓞 F) : F) ≤ 2 * g ∧ ∀ w : InfinitePlace F, (g : ℝ) / 2 ≤ w (s i)) ∧
    IsFinrankFinrankExistsPred (fun i => value_2 s (c i)) ((2 * g) ^ zmod_eq_of_measurable_lem F * g) ∧
    ∀ i, PolynomialRingsNs1378 (Real.log (2 * g)) (c i) (2 * ((2 * g) ^ zmod_eq_of_measurable_lem F * g))
def FinrankLogExpStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G D ε : ℝ), 1 ≤ G →
  IsFinrankFinrankExistsPred b G → 2 * Real.log (2 * finrank ℚ F * G) + 2 * logDef_62 F + 5 ≤ D → 0 < ε → ε ≤ Real.exp (-9 * D) →
  ∃ s : 𝓞 F, house (s : F) ≤ Real.exp (7 * D) ∧
    ∀ g, IsWittSubspaceExistsPred106 b g → IsFinrankExistsPred82 b ((s : F) * g) ε → IsMvpolyPolyInfPlaceIffPred g (Real.exp (7 * D)) ε D
def FinrankLogSumStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set F) (D ε : ℝ), 2 * logDef_62 F + 5 ≤ D →
  0 < ε → ε ≤ 1 → (∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
    IsMvpolyPolyInfPlaceIffPred (∑ g ∈ t, g) (Real.exp (7 * D)) ε D) →
  ∃ a : 𝓞 F, a ≠ 0 ∧ house (a : F) ≤ Real.exp (4 * D) ∧ ∀ g ∈ S, IsFinrankExistsPred82 (id : 𝓞 F → 𝓞 F) ((a : F) * g) ε
def ExpAbsStruct8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a : 𝓞 F) (A : ℝ), a ≠ 0 → house (a : F) ≤ Real.exp A →
  ∃ t : Fin (3 * zmod_eq_of_measurable_lem F) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ finrankExpDef_4 F * Real.exp A) ∧
    ∀ x : 𝓞 F, ∃ c, a ∣ x - value_2 t c ∧ ∀ J, |(c J : ℝ)| ≤ 2 ^ zmod_eq_of_measurable_lem F * (Real.exp A + 2)
def FinrankLogExpStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ) (a : 𝓞 F) (A : ℝ),
  1 ≤ G → IsFinrankFinrankExistsPred b G → a ≠ 0 → house (a : F) ≤ Real.exp A → logDef_62 F + Real.log (2 * G) ≤ A →
  ∃ t : Fin (zmod_eq_of_measurable_lem F + 1) → 𝓞 F, (∀ i, house ((t i : 𝓞 F) : F) ≤ Real.exp (3 * A)) ∧ ∀ x : 𝓞 F,
    ∃ (c : Fin (finrank ℚ F) → Finset (Fin (zmod_eq_of_measurable_lem F + 1)) → ℤ) (x₁ : 𝓞 F), a * x = ∑ i, value_2 t (c i) * b i + a * x₁ ∧
      house (x₁ : F) ≤ Real.exp (10 * zmod_eq_of_measurable_lem F * A) ∧
      ∀ i J, |(c i J : ℝ)| ≤ Real.exp (10 * zmod_eq_of_measurable_lem F * A) * (1 + house ((a * x : 𝓞 F) : F))
def IsMatrixAbsSumExistsPred : Prop := ∀ (d N : ℕ) (M : Matrix (Fin d) (Fin N) ℤ) (ε : ℝ), 0 < ε →
  (∀ (ξ : Fin N → ℤ) (y : Fin d → ℝ), (∀ j, |ξ j - ∑ i, y i * M i j| ≤ ε) → ∀ k : Fin N → ℤ, M.mulVec k = 0 → ξ ⬝ᵥ k = 0) →
  ∀ x : Fin N → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j = 0) → ∃ k : Fin N → ℤ, M.mulVec k = 0 ∧ ∀ j, |x j - k j| ≤ (N : ℝ) ^ 2 / ε
def IsMvpolyPolyIdealEqPred26 : Prop := InfPlaceFinrankLogStruct6 → FinrankLogExpStruct4 → FinrankLogSumStruct → ExpAbsStruct8 → FinrankLogExpStruct2 →
  IsMatrixAbsSumExistsPred → MatrixExpStruct

def primePrimeDef {F : Type} [Field F] [NumberField F] {r : ℕ} (s : Fin r → 𝓞 F) : Ideal (MvPolynomial (Fin r) ℤ) :=
  RingHom.ker (aeval s : MvPolynomial (Fin r) ℤ →ₐ[ℤ] 𝓞 F)
def ExpStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r k k' m : ℕ) (s : Fin r → 𝓞 F) (ℓ B B' : ℝ),
  (∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) →
  (∀ P, MatrixLinearTaylorNs2 ℓ k P B → IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) (Real.exp (2 * k * r) * B)) ∧
  (∀ P P', MatrixLinearTaylorNs2 (r := r) ℓ k P B → MatrixLinearTaylorNs2 ℓ k' P' B' → MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B'))) ∧
  ∀ c, PolynomialRingsNs1378 ℓ c B → ∃ P, MatrixLinearTaylorNs2 ℓ 1 P B ∧ aeval s P = value_2 s c
def ExpAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r r' : ℕ) (s : Fin r → 𝓞 F) (s' : Fin r' → 𝓞 F)
  (e : Fin r ↪ Fin r') (v : Fin r → ℤ) (Λ ℓ : ℝ), ExpAbsStruct14 s Λ → (∀ i, s' (e i) = s i + v i) → 1 ≤ ℓ → ℓ * r' ≤ Λ →
  (∀ i, |(v i : ℝ)| ≤ Real.exp ℓ) → (∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ) → ExpAbsStruct14 s' (10 * Λ + 5)
def FinrankExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ), IsPresentation s ℓ Λ →
  ∀ x : 𝓞 F, ∃ c, value_2 s c = x ∧ PolynomialRingsNs1378 ℓ c (8 * finrank ℚ F ^ 2 * house (x : F) + Real.exp (2 * Λ))
def MvpolyPolyIdealStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ),
  IsPresentation s ℓ Λ → ∃ κ : Fin (4 ^ r) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range κ) = primePrimeDef s ∧
    ∀ j, MatrixLinearTaylorNs2 ℓ 2 (κ j) (Real.exp (8 * Λ))
def MvpolyPolyIdealStruct62 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ : ℝ) (δ : 𝓞 F),
  IsPresentation s ℓ Λ → δ ∈ differentIdeal ℤ (𝓞 F) → house (δ : F) ≤ Real.exp Λ →
  ∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F))) ∧ MatrixLinearTaylorNs2 ℓ 4 P (Real.exp (40 * Λ))
def MvpolyPolySurjStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F),
  Function.Surjective (value_2 s) → (∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ η : MvPolynomial (Fin r) (𝓞 F), ∃ P, MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (C (δ ^ m ^ 3) * η)
def IsMvpolyPolyIdealExistsPred28 : Prop := ∀ (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ)) (p : ℕ), M.IsMaximal → p.Prime →
  (p : MvPolynomial (Fin r) ℤ) ∈ M → ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M
def MvpolyPolyIdealStruct76 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (s : Fin r → 𝓞 F)
  (M : Ideal (MvPolynomial (Fin r) ℤ)), Function.Surjective (value_2 s) → M.IsMaximal → primePrimeDef s ≤ M →
  ∃ f : Fin r → MvPolynomial (Fin r) ℤ, (∀ i, f i ∈ primePrimeDef s) ∧ ∃ t ∉ M, ∀ P ∈ primePrimeDef s, t * P ∈ Ideal.span (Set.range f)
def MvpolyPolySurjStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (δ : 𝓞 F), δ ≠ 0 →
  Function.Surjective (value_2 s) → (∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
  ∀ P, MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s P) 0 → P ∈ primePrimeDef s ^ a
def ExpStruct14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r a : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  1 ≤ B → ∀ P, MatrixLinearTaylorNs6 a (mvpolyPolyMvpolyDef_258 s P) 0 → IsMvpolyPolyExpLePred6 ℓ (a + 1) (mvpolyPolyMvpolyDef_258 s P) B →
    ∃ P', MatrixLinearTaylorNs6 (a + 1) (mvpolyPolyMvpolyDef_258 s P') (mvpolyPolyMvpolyDef_258 s P) ∧ MatrixLinearTaylorNs2 ℓ (4 * a + 1) P' (Real.exp (70 * (a + 1) ^ 2 * Λ) * B)
def ExpStruct22 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ η, IsMvpolyPolyExpLePred6 ℓ m η B → ∃ P, IsMvpolyPolyExpLePred6 ℓ m (η - mvpolyPolyMvpolyDef_258 s P) (Real.exp (10 * m * Λ)) ∧
    MatrixLinearTaylorNs2 ℓ (3 * m) P (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) * B + Real.exp (3 * m * Λ))
def ExpStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r m : ℕ) (s : Fin r → 𝓞 F) (ℓ Λ B : ℝ), IsPresentation s ℓ Λ →
  0 ≤ B → ∀ P, IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) B → ∃ P', MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P') (mvpolyPolyMvpolyDef_258 s P) ∧
    MatrixLinearTaylorNs2 ℓ (4 * m) P' (Real.exp (30 * m ^ 3 * (r + zmod_eq_of_measurable_lem F)) * B + Real.exp (200 * m ^ 3 * Λ))
def MvpolyPolySurjStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ : 𝓞 F), δ ≠ 0 → ∃ θ : 𝓞 F,
  house (θ : F) ≤ finrankExpDef_4 F * house (δ : F) ^ 2 ∧ ∀ (r : ℕ) (s : Fin r → 𝓞 F) (i₁ : Fin r) (v : ℤ), s i₁ = θ + v →
    Function.Surjective (value_2 s) → (∀ i, ∃ P, MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (C δ * (X i : MvPolynomial (Fin r) (𝓞 F)))) →
    ∀ i, ∃ (a : 𝓞 F) (P : MvPolynomial (Fin r) ℤ), MatrixLinearTaylorNs6 2 (mvpolyPolyMvpolyDef_258 s P) (X i - C a * X i₁)

end Arithmetic2.AllDegreesForm
