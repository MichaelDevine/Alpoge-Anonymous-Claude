import Proofs.NumberField.NumberFieldMod26

namespace aux_sym_5167.AuxNs2369
open Module NumberField

def numberFieldFinrankDef_3 (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → numberFieldDef_109 γ n auxDef_2278 ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.aux_sym_2928 = γ → P.aux_sym_327 = n - 1 → auxDef_2278 F P ≤ (1 + ε) * P.aux_decl_261 + G s

theorem aux_lem_8773 {G : ℕ → ℕ} (aux_sym_8326 : numberFieldFinrankDef_37 G) : numberFieldFinrankDef_3 G := by
  refine fun γ n hn hyp => ⟨aux_lem_3872 γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := aux_lem_16633 aux_lem_277 weilOfDiscs aux_sym_8326 s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.le_of_number_field_lem_24]

end aux_sym_5167.AuxNs2369
