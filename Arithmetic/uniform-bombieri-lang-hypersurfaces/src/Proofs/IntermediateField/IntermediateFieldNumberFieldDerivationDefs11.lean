import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix48

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial NumberField Module Height IsDedekindDomain V.aux_sym_956 V.aux_sym_7037

structure AuxNs2966 (M : ℕ) : Type 1 where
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

attribute [instance] AuxNs2966.field AuxNs2966.charZero

variable {M r : ℕ}

def AuxNs2966.AuxNs32 (X : AuxNs2966 M) (g : ℕ) : Prop := ∀ b, aux_sym_9536 g (X.x ∘ X.T) (X.x b)

def AuxNs2966.aux_sym_219 (X : AuxNs2966 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det

def AuxNs2966.AuxNs6166 (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), mvpolyAlgHomAevalDef_18 ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.aux_sym_219 u ≠ 0 ∧ f / (X.x b ^ k * X.aux_sym_219 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def aux_decl_297 (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def AuxStruct29 (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ aux_sym_388 g (B j)) ∧ ∀ i, aux_sym_388 g (p i)

variable (G : ℕ → ℕ)

def numberFieldMvpolyFinrankDef_5 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : AuxNs2966 M) (q : X.K), AuxStruct29 g B e p → X.AuxNs32 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.AuxNs6166 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), AuxNs3351 X.x y →
    aux_sym_6190 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) + (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def numberFieldMvpolyFinrankDef_30 : Prop := ∀ (g M r N : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (α β : ℝ), AuxStruct29 g B e p → 0 ≤ α → 0 ≤ β →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : AuxNs2966 M, 0 < X.n → AuxNs3351 X.x y → (∀ ρ, aux_sym_388 g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g ∧ m ≤ α * j ∧ k ≤ β * j ∧ q ≠ 0 ∧
        ∀ i, X.AuxNs6166 B m k (aeval X.x (p i) ^ j * q)) →
    logHeight (fun i => aeval y (p i)) ≤
      α * (aux_decl_297 B e y + Real.log |(discr F : ℝ)|) + (β + 1 / (g + 1)) * logHeight y + G (g + finrank ℚ F)

def const : ℕ → ℕ := aux_sym_1727^[24] fun b => ack (4 * b + 21) (b + 5)

def AuxNs3439 : Prop := Computable const ∧ numberFieldMvpolyFinrankDef_5 const ∧ numberFieldMvpolyFinrankDef_30 const

end aux_sym_5167.AuxNs228
