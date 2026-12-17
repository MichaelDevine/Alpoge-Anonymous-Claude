module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14
public import Proofs.IntermediateField.IntermediateFieldValuationDerivation21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289
open Polynomial AuxNs5957

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def auxDef_5298 (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def AuxNs652 (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ h_step_25781 : Finset M, (∀ g ∈ h_step_25781, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_25781, auxDef_5298 O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, auxDef_5298 O strict D' g
end Defs

def AuxNs1551 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, auxDef_5298 O strict D (f.coeff i / f.coeff j)) → auxDef_5298 O strict D x

def coeffMultisetProdDef : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def multisetEvalProdDef : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def intermediateFieldFinsetDef : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ h_step_25781 : Finset M, (∀ g ∈ h_step_25781, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_25781, auxDef_5298 O strict D g) →
    auxDef_5298 O strict D x

def intermediateFieldDef_42 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, AuxNs652 O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def intermediateFieldDef_4 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, AuxNs652 O K₀ ⊤

structure aux_sym_3292 (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : AuxStruct13 K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] aux_sym_3292.field

def aux_sym_3292.size {K : Type} [Field K] (σ : aux_sym_3292 K) (g : K) : ℝ := σ.w (σ.z.val g)

def aux_sym_3292.AuxNs1035 {K : Type} [Field K] (σ : aux_sym_3292 K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def algHomEventuallyDef : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → aux_sym_3292 K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def intermediateFieldDerivationDef_17 {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, auxDef_2958 κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def intermediateFieldDef_48 {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def auxDef_5383 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → aux_sym_7846 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ aux_sym_7846 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = aux_sym_7846 D (Function.update τ a g) / aux_sym_7846 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, auxDef_5298 O (O.valuation (τ a) ≠ 1) (D' a) g

def intermediateFieldDerivationFinsetDef_6 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → intermediateFieldDerivationDef_17 κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldDef_48 κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : aux_sym_3292 K, σ.AuxNs1035 G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (aux_sym_7846 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (aux_sym_7846 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def intermediateFieldDerivationFinsetDef_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → AuxNs1177 κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, aux_sym_7846 D τ ≠ 0 ∧ ∀ a, τ a ∈ intermediateFieldDef_48 κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : aux_sym_3292 K, σ.AuxNs1035 G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (aux_sym_7846 D (Function.update τ a u) / aux_sym_7846 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (aux_sym_7846 D (Function.update τ a u) / aux_sym_7846 D τ) < 1)

def derivationAlgHomDef_37 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def auxDef_12408 : Prop := AuxNs1551 → coeffMultisetProdDef → multisetEvalProdDef → intermediateFieldFinsetDef
def auxDef_2788 : Prop := intermediateFieldDerivationDef_9 → intermediateFieldDef_42
def auxDef_5218 : Prop := intermediateFieldFinsetDef → intermediateFieldDef_42 → intermediateFieldDef_4
def auxDef_6745 : Prop :=
  intermediateFieldDerivationDef_9 → intermediateFieldDerivationDef_13 → derivationAlgHomDef_37 → algHomEventuallyDef → auxDef_5383 → intermediateFieldDef_4 → intermediateFieldDerivationFinsetDef_6
def auxDef_14158 : Prop := derivationAlgHomDef_37 → algHomEventuallyDef → auxDef_5383 → intermediateFieldFinsetDef → intermediateFieldDerivationFinsetDef_2

theorem aux_lem_25942 (dual : intermediateFieldDerivationDef_9) (ext : intermediateFieldDerivationDef_13) (simple : AuxNs1551)
    (aux_sym_6434 : coeffMultisetProdDef) (aux_sym_3679 : multisetEvalProdDef) (limit : algHomEventuallyDef) (lift : derivationAlgHomDef_37) (aux_sym_9131 : auxDef_5383)
    (aux_sym_4310 : auxDef_12408) (step : auxDef_2788) (top : auxDef_5218) (aux_sym_2013 : auxDef_6745)
    (bound : auxDef_14158) : intermediateFieldDerivationFinsetDef_6 ∧ intermediateFieldDerivationFinsetDef_2 :=
  ⟨aux_sym_2013 dual ext lift limit aux_sym_9131 (top (aux_sym_4310 simple aux_sym_6434 aux_sym_3679) (step dual)),
    bound lift limit aux_sym_9131 (aux_sym_4310 simple aux_sym_6434 aux_sym_3679)⟩

end aux_sym_5167.V.AuxNs289
