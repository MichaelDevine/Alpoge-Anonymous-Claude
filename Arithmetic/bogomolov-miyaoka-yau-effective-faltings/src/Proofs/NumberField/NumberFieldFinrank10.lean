import Proofs.NumberField.NumberFieldPolyFinrank8
import Proofs.NumberField.NumberFieldFinrankDefs2

noncomputable section
namespace aux_sym_5167.AuxNs2369
open Module NumberField

def auxDef_2278 : numberFieldDef_179 := fun _ _ _ P => sInf {h | P.numberFieldPolyFinrankDef_55 h}

def auxDef_4946 : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → numberFieldDef_109 γ n auxDef_2278

def numberFieldFinrankDef_107 (G : ℕ → ℕ) : Prop := ∀ (s : ℕ) (F : Type) [Field F] [NumberField F] (P : Pair F),
  finrank ℚ F ≤ s → 2 < 2 * P.C.aux_sym_2928 + P.aux_sym_327 → P.C.aux_sym_2928 + P.aux_sym_327 ≤ s →
    auxDef_2278 F P ≤ (1 + 1 / (s + 1)) * P.aux_decl_261 + G s

theorem aux_lem_21136 (aux_sym_6331 : auxDef_12521) (aux_sym_8326 : auxDef_5629) : auxDef_4946 := by
  intro γ n hn hyp Φ
  obtain ⟨c, hc⟩ := aux_sym_6331 γ (n - 1) (by omega) Φ.toAuxStruct323 _ _ _ _ _ Φ.aux_sym_7363 Φ.pos Φ.presentation
  obtain ⟨c', hc'⟩ := aux_sym_8326 γ (n - 1) (by omega) Φ.toAuxStruct323 _ _ _ _ _ Φ.aux_sym_7363 Φ.pos Φ.presentation
  refine ⟨max c c', fun F _ _ P w gen hw => ?_⟩
  have low : w - c ∈ lowerBounds {h | P.numberFieldPolyFinrankDef_55 h} := fun h hh => sub_le_iff_le_add.2 (hc F P w gen hw h hh)
  have h₁ : auxDef_2278 F P ≤ w + c' := csInf_le ⟨_, low⟩ (hc' F P w gen hw)
  have h₂ : w - c ≤ auxDef_2278 F P := le_csInf ⟨_, hc' F P w gen hw⟩ low
  exact abs_le.2 ⟨by linarith [le_max_left c c'], by linarith [le_max_right c c']⟩

theorem aux_lem_16633 {G : ℕ → ℕ} (all : AuxNs416) (aux_sym_6331 : auxDef_12521) (aux_sym_8326 : numberFieldFinrankDef_37 G) :
    numberFieldFinrankDef_107 G := by
  intro s F _ _ P deg hyp le
  obtain ⟨N, Φ, hΦ⟩ := all _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := aux_sym_6331 _ _ hyp (Φ i).toAuxStruct323 _ _ _ _ _ (Φ i).aux_sym_7363 (Φ i).pos (Φ i).presentation
  exact csInf_le ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩ (aux_sym_8326 s F P deg le)

end aux_sym_5167.AuxNs2369
