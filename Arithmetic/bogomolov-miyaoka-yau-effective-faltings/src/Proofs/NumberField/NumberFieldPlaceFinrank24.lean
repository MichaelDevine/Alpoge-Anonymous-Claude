import Proofs.NumberField.NumberFieldPlaceMvpoly88

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module

def numberFieldExpDef_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  traceDef_2 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-numberFieldFinrankLogDef_102 F) ≤ house x

def numberFieldIdealExpDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-numberFieldFinrankLogDef_102 F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ traceDef_2 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, traceDef_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def auxDef_11605 : Prop := numberFieldExpDef_10 → numberFieldIdealExpDef

def numberFieldFinrankDef_70 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExpDef F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def numberFieldFinrankFinsetDef_25 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), traceFinrankDef_3 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, traceDef_2 b t) ∧
    ∀ g, traceDef_2 b g → ∃ t ∈ T, traceDef_2 (id : 𝓞 F → 𝓞 F) (g - t)

def numberFieldPlaceFinrankDef_93 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def numberFieldFinsetCardDef : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, traceDef_2 b l → ∃ t ∈ T, traceDef_2 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ auxDef_6774 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, traceDef_2 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def auxDef_3402 : Prop := numberFieldFinrankDef_70 → numberFieldFinrankFinsetDef_25 → numberFieldPlaceFinrankDef_93 →
  numberFieldFinsetCardDef → numberFieldIdealExpDef → numberFieldFinrankExpDef_6

theorem aux_lem_5374 (hl : numberFieldExpDef_10) (hlo : auxDef_11605)
    (hb : numberFieldFinrankDef_70) (hc : numberFieldFinrankFinsetDef_25) (hi : numberFieldPlaceFinrankDef_93) (hn : numberFieldFinsetCardDef)
    (h : auxDef_3402) : numberFieldFinrankExpDef_6 :=
  h hb hc hi hn (hlo hl)

end aux_sym_5167.aux_sym_10058
