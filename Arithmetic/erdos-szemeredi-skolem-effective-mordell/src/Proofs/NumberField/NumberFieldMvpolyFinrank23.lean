module
public import Proofs.MvPolynomial.Mvpoly
public import Proofs.NumberField.NumberFieldMvpolyFinrank65
public import Proofs.NumberField.NumberFieldMvpolyFinrank34
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly3
public import Proofs.NumberField.NumberFieldMvpoly5
public import Proofs.NumberField.NumberFieldMvpolyFinrank52

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def numberFieldDef_162 {F : Type} [Field F] [NumberField F] {δ : ℕ} (f : AuxNs2124 F δ) : Prop :=
  f.AuxNs3507 ∧ ∀ g M, f.AuxNs39 g M → g.AuxNs3507 → f.size ≤ g.size

def numberFieldMvpolyFinrankDef_52 : Prop :=
  ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), mvpolyDef_47 G e ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, auxDef_10038 x →
      aeval (fun p => x p.1 p.2) G ≠ 0 →
        logHeight (prodDef_24 x) ≤ idealLogSumDef_2 x + ε * sumDef_78 x + C * (1 + log |(discr F : ℝ)|)

def auxDef_3666 : Prop := aux_sym_4157.auxDef_7018 → numberFieldMvpolyFinrankDef_52

def numberFieldFinrankDef_104 : Prop :=
  ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : AuxNs2124 F δ),
    numberFieldDef_162 f → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.auxDef_7416 (u i)) →
      (∀ s, auxDef_10038 (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ sumDef_78 (choice f u s)

def numberFieldDef_62 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : AuxNs2124 F δ, f.auxDef_2468 B

def numberFieldDef_129 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ δ, 2 ≤ δ → ∃ B : ℕ, ∀ f : AuxNs2124 F δ, numberFieldDef_162 f → f.auxDef_2468 B) → numberFieldDef_62 F

def numberFieldDef_200 : Prop :=
  auxDef_8208 → auxDef_13398 → auxDef_9831 → auxDef_6897 → numberFieldMvpolyFinrankDef_52 → numberFieldFinrankDef →
    numberFieldDef_129 → numberFieldDef_101 → numberFieldDef_188 → numberFieldFinrankDef_104 → AuxNs4317 → numberFieldDef_3 →
      ∀ (F : Type) [Field F] [NumberField F], numberFieldDef_62 F

def auxDef_13036 : Prop := numberFieldFinrankDef_104 → AuxNs96

end aux_sym_5167.AuxNs1607
