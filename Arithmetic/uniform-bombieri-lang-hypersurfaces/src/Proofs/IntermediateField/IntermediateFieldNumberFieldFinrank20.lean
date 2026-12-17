module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank18
public import Proofs.IntermediateField.IntermediateFieldFinrankAlgHom3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Height Module

def auxDef_520 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g → ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), AuxNs6188 F K n t y c

def intermediateFieldFinrankDef_2 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K)
  (c : Fin (n + 1) × Fin (n + 1) → F), AuxNs6188 F K n t y c → finrank (IntermediateField.adjoin F {t}) K ≤ n

def numberFieldDef_144 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n n' : ℕ) (h : ℝ),
  n ≤ n' → auxDef_105 F K n h → auxDef_105 F K n' h

def numberFieldFinrankAlgHomDef_25 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), AuxNs6188 F K n t y c →
      {O ∈ aux_decl_802 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        logHeight₁ a ≤ A * (logHeight c + d + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def numberFieldFinrankAlgHomDef_10 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g → ∀ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), AuxNs6188 F K n t y c →
      ∀ J : ℝ, logHeight c ≤ J →
        (N : ℕ∞) < {O ∈ aux_decl_802 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          logHeight₁ a ≤ A * J}.encard →
        auxDef_105 F K n₀ (η * J + C * (1 + Real.log |(discr F : ℝ)|))

def intermediateFieldFinrankAlgHomDef_6 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K →
  ∀ (t : K) (n : ℕ), Transcendental F t → finrank (IntermediateField.adjoin F {t}) K ≤ n → ∀ Z : Set F,
    {O ∈ aux_decl_802 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤ n * Z.encard

def AuxNs4552 : Prop := intermediateFieldFinrankAlgHomDef_5 → intermediateFieldFinrankAlgHomDef_6

def auxDef_6516 : Prop := auxDef_520 → intermediateFieldFinrankDef_2 → numberFieldDef_144 → intermediateFieldFinrankAlgHomDef_6 → aux_sym_5167.AuxNs1607.numberFieldDef_3 →
  (∀ d : ℕ, numberFieldFinrankAlgHomDef_25 {d}) → (∀ d : ℕ, numberFieldFinrankAlgHomDef_10 {d}) → numberFieldDef_202

def auxDef_3865 : Prop := auxDef_520 → numberFieldDef_144 → numberFieldFinrankAlgHomDef_25 Set.univ → numberFieldFinrankAlgHomDef_10 Set.univ → AuxNs68

end aux_sym_5167.aux_sym_9420
