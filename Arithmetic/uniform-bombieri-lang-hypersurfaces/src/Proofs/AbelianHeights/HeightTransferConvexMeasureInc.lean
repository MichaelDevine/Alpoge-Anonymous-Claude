import Proofs.PolynomialRings.SchemeSettingPolynomialRingsNs1224
import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial NumberField Module Height IsDedekindDomain V.SchemeSetting V.EffectiveForm

structure ConvexMeasureIncNs (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] ConvexMeasureIncNs.field ConvexMeasureIncNs.charZero

variable {M r : ℕ}

def ConvexMeasureIncNs.PolynomialRingsNs10 (X : ConvexMeasureIncNs M) (g : ℕ) : Prop := ∀ b, AlgOfSize g (X.x ∘ X.T) (X.x b)

def ConvexMeasureIncNs.combinatorics_graph_le_lem_16 (X : ConvexMeasureIncNs M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det

def ConvexMeasureIncNs.AbelianHeightsNs520 (X : ConvexMeasureIncNs M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), IsDivisorial ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.combinatorics_graph_le_lem_16 u ≠ 0 ∧ f / (X.x b ^ k * X.combinatorics_graph_le_lem_16 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def count_2 (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def Data2 (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ Bounded2 g (B j)) ∧ ∀ i, Bounded2 g (p i)

variable (G : ℕ → ℕ)

def IsMvpolyPolyLogHeightExistsPred2 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ConvexMeasureIncNs M) (q : X.K), Data2 g B e p → X.PolynomialRingsNs10 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count_2 B e y + Real.log |(discr F : ℝ)|) + (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def IsMvpolyPolyExistsPred86 : Prop := ∀ (g M r N : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (α β : ℝ), Data2 g B e p → 0 ≤ α → 0 ≤ β →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : ConvexMeasureIncNs M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded2 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g ∧ m ≤ α * j ∧ k ≤ β * j ∧ q ≠ 0 ∧
        ∀ i, X.AbelianHeightsNs520 B m k (aeval X.x (p i) ^ j * q)) →
    logHeight (fun i => aeval y (p i)) ≤
      α * (count_2 B e y + Real.log |(discr F : ℝ)|) + (β + 1 / (g + 1)) * logHeight y + G (g + finrank ℚ F)

def const : ℕ → ℕ := jump^[24] fun b => ack (4 * b + 21) (b + 5)

def ExplicitInequalities : Prop := Computable const ∧ IsMvpolyPolyLogHeightExistsPred2 const ∧ IsMvpolyPolyExistsPred86 const

end Arithmetic2.HeightTransfer
