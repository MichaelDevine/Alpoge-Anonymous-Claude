module
public import Proofs.WittSubspace.VAbelianHeights608
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144
open Polynomial MatrixLinearNs2526

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def IsValLePred10 (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def SchemesCurvesNs66 (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ h_step_hyp_29174 : Finset M, (∀ g ∈ h_step_hyp_29174, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_hyp_29174, IsValLePred10 O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, IsValLePred10 O strict D' g
end Defs

def MatrixLinearNs602 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, IsValLePred10 O strict D (f.coeff i / f.coeff j)) → IsValLePred10 O strict D x

def CoeffValStruct : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def DerivValStruct : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def ArtinGaloisStruct72 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ h_step_hyp_29174 : Finset M, (∀ g ∈ h_step_hyp_29174, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_hyp_29174, IsValLePred10 O strict D g) →
    IsValLePred10 O strict D x

def ArtinGaloisStruct364 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, SchemesCurvesNs66 O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def ArtinGaloisStruct38 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, SchemesCurvesNs66 O K₀ ⊤

structure ArtinGaloisDefsNs6 (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : CoreArithmeticNs62 K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] ArtinGaloisDefsNs6.field

def ArtinGaloisDefsNs6.size {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) (g : K) : ℝ := σ.w (σ.z.val g)

def ArtinGaloisDefsNs6.MatrixLinearNs364 {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def ValStruct14 : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → ArtinGaloisDefsNs6 K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def IsArtinGaloisPropPred130 {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, IsPolynomialRingsEqZeroPred8 κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def artinGaloisDef_1028 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def ValStruct28 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → abelianHeightsDef_608 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ abelianHeightsDef_608 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = abelianHeightsDef_608 D (Function.update τ a g) / abelianHeightsDef_608 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, IsValLePred10 O (O.valuation (τ a) ≠ 1) (D' a) g

def ArtinGaloisStruct666 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → IsArtinGaloisPropPred130 κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ artinGaloisDef_1028 κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ArtinGaloisDefsNs6 K, σ.MatrixLinearNs364 G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def ArtinGaloisStruct244 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → TorusFourierNs6 κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, abelianHeightsDef_608 D τ ≠ 0 ∧ ∀ a, τ a ∈ artinGaloisDef_1028 κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ArtinGaloisDefsNs6 K, σ.MatrixLinearNs364 G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (abelianHeightsDef_608 D (Function.update τ a u) / abelianHeightsDef_608 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (abelianHeightsDef_608 D (Function.update τ a u) / abelianHeightsDef_608 D τ) < 1)

def ArtinGaloisStruct676 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def IsArtinGaloisEqPred1964 : Prop := MatrixLinearNs602 → CoeffValStruct → DerivValStruct → ArtinGaloisStruct72
def IsArtinGaloisEqPred430 : Prop := PolynomialRingsStruct130 → ArtinGaloisStruct364
def IsArtinGaloisEqPred844 : Prop := ArtinGaloisStruct72 → ArtinGaloisStruct364 → ArtinGaloisStruct38
def IsArtinGaloisEqPred1058 : Prop :=
  PolynomialRingsStruct130 → PolynomialRingsStruct226 → ArtinGaloisStruct676 → ValStruct14 → ValStruct28 → ArtinGaloisStruct38 → ArtinGaloisStruct666
def IsArtinGaloisEqPred2238 : Prop := ArtinGaloisStruct676 → ValStruct14 → ValStruct28 → ArtinGaloisStruct72 → ArtinGaloisStruct244

theorem artin_galois_prop_lem_2428 (dual : PolynomialRingsStruct130) (ext : PolynomialRingsStruct226) (simple : MatrixLinearNs602)
    (IsMatrixLePred24 : CoeffValStruct) (sum_ne_zero_of_abs_lem : DerivValStruct) (limit : ValStruct14) (lift : ArtinGaloisStruct676) (matrix_linear_mem_of_val_lem_10 : ValStruct28)
    (core_arithmetic_prop_lem_1492 : IsArtinGaloisEqPred1964) (step : IsArtinGaloisEqPred430) (top : IsArtinGaloisEqPred844) (contDef_14 : IsArtinGaloisEqPred1058)
    (bound : IsArtinGaloisEqPred2238) : ArtinGaloisStruct666 ∧ ArtinGaloisStruct244 :=
  ⟨contDef_14 dual ext lift limit matrix_linear_mem_of_val_lem_10 (top (core_arithmetic_prop_lem_1492 simple IsMatrixLePred24 sum_ne_zero_of_abs_lem) (step dual)),
    bound lift limit matrix_linear_mem_of_val_lem_10 (core_arithmetic_prop_lem_1492 simple IsMatrixLePred24 sum_ne_zero_of_abs_lem)⟩

end Arithmetic2.V.CoreArithmeticNs144
