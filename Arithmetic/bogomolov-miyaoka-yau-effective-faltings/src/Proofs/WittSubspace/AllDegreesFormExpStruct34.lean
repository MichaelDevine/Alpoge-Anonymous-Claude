import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExistsPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module

def ExpStruct34 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-discrFinrankLogDef_4 F) ≤ house x

def IdealExpStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-discrFinrankLogDef_4 F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def IsWittSubspaceEqPred1304 : Prop := ExpStruct34 → IdealExpStruct

def FinrankNcardAbsStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExpDef_4 F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def FinrankCardStruct6 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), IsFinrankFinrankExistsPred b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, IsWittSubspaceExistsPred106 b t) ∧
    ∀ g, IsWittSubspaceExistsPred106 b g → ∃ t ∈ T, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (g - t)

def InfPlaceIdealNormIdealStruct24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def CardNcardAbsStruct : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, IsWittSubspaceExistsPred106 b l → ∃ t ∈ T, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ IsFinrankExistsPred82 b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, IsWittSubspaceExistsPred106 (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def IsWittSubspaceEqPred400 : Prop := FinrankNcardAbsStruct2 → FinrankCardStruct6 → InfPlaceIdealNormIdealStruct24 →
  CardNcardAbsStruct → IdealExpStruct → FinrankLogExpStruct4

theorem witt_subspace_prop_lem_162 (hl : ExpStruct34) (hlo : IsWittSubspaceEqPred1304)
    (hb : FinrankNcardAbsStruct2) (hc : FinrankCardStruct6) (hi : InfPlaceIdealNormIdealStruct24) (hn : CardNcardAbsStruct)
    (h : IsWittSubspaceEqPred400) : FinrankLogExpStruct4 :=
  h hb hc hi hn (hlo hl)

end Arithmetic2.AllDegreesForm
