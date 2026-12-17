module
public import Proofs.IntermediateField.IntermediateFieldKaehlerFinrankDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace14

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Height Module

def AuxNs6188 (F K : Type) [Field F] [Field K] [Algebra F K] (n : ℕ) (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F) :
    Prop :=
  Transcendental F t ∧ IntermediateField.adjoin F {t, y} = ⊤ ∧ c ≠ 0 ∧
    ∑ p, algebraMap F K (c p) * t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) = 0

def auxDef_105 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (n : ℕ) (h : ℝ) : Prop :=
  ∃ (t y : K) (c : Fin (n + 1) × Fin (n + 1) → F), AuxNs6188 F K n t y c ∧ logHeight c ≤ h

def numberFieldDef_202 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g → (aux_decl_802 F K).encard ≤ B

def AuxNs68 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ N n : ℕ, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g →
    (N : ℕ∞) < (aux_decl_802 F K).encard → auxDef_105 F K n (C * (1 + Real.log |(discr F : ℝ)|))

def AuxNs1607 : Prop := ∀ g : ℕ, 2 ≤ g → ∀ d : ℕ, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K], IntermediateFieldAlgHomStruct F K → aux_sym_2928 F K = g →
    (aux_decl_802 F K).encard ≤ B

def auxDef_190 (𝒟 : Set ℕ) : Prop := aux_sym_5167.V.numberFieldFinrankFinsetDef_17 𝒟 fun C L => C * (1 + L)

def aux_sym_6479 : Prop := ∀ d : ℕ, aux_sym_5167.V.numberFieldFinrankFinsetDef_17 {d} fun C L => L + C

end aux_sym_5167.aux_sym_9420
