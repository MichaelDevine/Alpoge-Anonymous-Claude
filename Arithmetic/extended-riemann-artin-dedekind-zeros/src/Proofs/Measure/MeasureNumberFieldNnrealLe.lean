module
public import Proofs.Measure.MeasurableMeasureIntegrable148
public import Proofs.General.AuxLeLemmas180
public import Proofs.Measure.MeasureIntegrableIntegralLe46

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs5846
open aux_sym_4249 aux_sym_10020 AuxNs355
open Set

theorem aux_le_lem_1863 {𝔏 : Type} [aux_sym_7861 𝔏] (u : aux_sym_6440 𝔏) {lo hi : ℝ} (h_step_26770 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 B) u - aux_sym_6129 (aux_sym_6440.aux_sym_294 A) u ∧
      aux_sym_6129 (aux_sym_6440.aux_sym_294 B) u - aux_sym_6129 (aux_sym_6440.aux_sym_294 A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.aux_sym_366 (-lo)).step 0 = ⊤ := by rw [aux_sym_6440.aux_sym_3903]; simpa using hlo
  have h_step_45126 : ∀ a, hi - lo < a → (u.aux_sym_366 (-lo)).step a = ⊥ := fun a ha => by
    rw [aux_sym_6440.aux_sym_3903]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := aux_sym_9833.Field.aux_le_lem_8676 (u.aux_sym_366 (-lo)) le_rfl (by linarith) hs0 h_step_45126 hAB
  rw [aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_8348, aux_sym_6440.aux_eq_lem_8348] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end aux_sym_9833.Field.AuxNs5846
