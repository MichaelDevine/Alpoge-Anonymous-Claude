import Proofs.Scheme.SchemeNumberFieldFinrank3

noncomputable section
namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 Module NumberField Polynomial

def Pair.numberFieldPolyFinrankDef_55 {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.polyAevalDef_25 u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight_2 α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.aux_sym_2928 → laurentAlgHomDef_15 P.x j → P.laurentIdealAlgHomDef j I → DivisorHeightLe2 P.C.aux_sym_2928 I (finrank ℚ F * h)

def numberFieldDef_164 (g n : ℕ) (Q : ∀ {F : Type} [Field F] [NumberField F], Pair F → ℝ → ℝ → Prop) : Prop :=
  ∀ (Φ : AuxStruct323) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k : ℕ),
    schemeDef_130 Φ.π Φ.aux_decl_95 → 0 < k → aux_decl_163 Φ.aux_decl_95 s r k → ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F]
      (P : Pair F) (w : ℝ), P.C.aux_sym_2928 = g → Φ.schemeNumberFieldFinrankDef s r k n P w → Q P w c

def auxDef_12521 : Prop := ∀ g n, 2 < 2 * g + n → numberFieldDef_164 g n fun P w c => ∀ h, P.numberFieldPolyFinrankDef_55 h → w ≤ h + c

def auxDef_5629 : Prop := ∀ g n, 2 < 2 * g + n → numberFieldDef_164 g n fun P w c => P.numberFieldPolyFinrankDef_55 (w + c)

def numberFieldFinrankDef_37 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F), finrank ℚ F ≤ s →
  P.C.aux_sym_2928 + P.aux_sym_327 ≤ s → P.numberFieldPolyFinrankDef_55 ((1 + 1 / (s + 1)) * P.aux_decl_261 + G s)

def numberFieldFinrankDef_48 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → ∀ h, numberFieldDef_196 γ n h → ∃ c : ℝ,
  ∀ (s : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s → γ + n ≤ s + 1 → ∀ P : Pair F, P.C.aux_sym_2928 = γ →
    P.aux_sym_327 = n - 1 → h F P ≤ (1 + 1 / (s + 1)) * P.aux_decl_261 + G s + c

end aux_sym_5167.AuxNs2369
