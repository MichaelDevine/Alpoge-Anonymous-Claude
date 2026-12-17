module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank20

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Module Polynomial AuxNs3019.AuxNs6255

def AuxNs5932 : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n : ℕ, ∀ (F : Type) [Field F] [CharZero F] (K : Type) [Field K]
  [Algebra F K], AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g → ∃ (G : F[X][X]) (t y : K), AuxNs3019.AuxNs6255.AuxNs6188 G t y ∧ auxDef_682 G n

def AuxNs3721 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], AuxNs699 F K → IntermediateFieldAlgHomStruct F K

def numberFieldPolyFinrankDef_46 (𝒟 : Set ℕ) : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ d ∈ 𝒟, ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g → ∀ (G : F[X][X]) (t y : K), AuxNs3019.AuxNs6255.AuxNs6188 G t y → auxDef_682 G n →
      {O ∈ aux_decl_252 F K | ¬ ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
        aux_sym_4157.ht a ≤ A * (aux_decl_136 G + 1 + C * (1 + Real.log |(discr F : ℝ)|))}.encard ≤ N

def numberFieldPolyFinrankDef_63 (𝒟 : Set ℕ) : Prop := ∀ g : ℕ, 2 ≤ g → ∃ n₀ : ℕ, ∀ (n : ℕ) (A η : ℝ), 0 < η → ∃ N : ℕ, ∀ d ∈ 𝒟,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    AuxNs699 F K → AuxNs3019.AuxNs6255.aux_sym_2928 F K = g → ∀ (G : F[X][X]) (t y : K), AuxNs3019.AuxNs6255.AuxNs6188 G t y → auxDef_682 G n →
      ∀ J : ℝ, aux_decl_136 G ≤ J →
        (N : ℕ∞) < {O ∈ aux_decl_252 F K | ∃ a : F, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1 ∧
          aux_sym_4157.ht a ≤ A * J}.encard →
        ∃ (G' : F[X][X]) (t' y' : K), AuxNs3019.AuxNs6255.AuxNs6188 G' t' y' ∧ auxDef_682 G' n₀ ∧
          aux_decl_136 G' ≤ η * J + C * (1 + Real.log |(discr F : ℝ)|)

def intermediateFieldFinrankAlgHomDef_4 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K], AuxNs699 F K →
  ∀ t : K, Transcendental F t → ∀ Z : Set F,
    {O ∈ aux_decl_252 F K | ∃ a ∈ Z, t ∈ O ∧ O.valuation (t - algebraMap F K a) < 1}.encard ≤
      finrank (IntermediateField.adjoin F {t}) K * Z.encard

def auxDef_5164 : Prop := AuxNs3721 → intermediateFieldFinrankAlgHomDef_6 → intermediateFieldFinrankAlgHomDef_4

def numberFieldFinrankDef_68 : Prop := ∀ (d : ℕ) (B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {a : F | aux_sym_4157.ht a ≤ B}.encard ≤ k

def auxDef_2244 : Prop := aux_sym_5167.AuxNs1607.numberFieldDef_3 → numberFieldFinrankDef_68

def auxDef_2771 : Prop := AuxNs5932 → intermediateFieldFinrankAlgHomDef_4 → numberFieldFinrankDef_68 → (∀ d : ℕ, numberFieldPolyFinrankDef_46 {d}) →
  (∀ d : ℕ, numberFieldPolyFinrankDef_63 {d}) → numberFieldDef_7

def auxDef_13135 : Prop := AuxNs5932 → numberFieldPolyFinrankDef_46 Set.univ → numberFieldPolyFinrankDef_63 Set.univ → numberFieldPolyFinrankDef_18

end aux_sym_5167.aux_sym_9420
