import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem aux_lem_29739 : auxDef_4372 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ aux_decl_303 n₀ n₁) : ∀ᶠ i in U, AuxNs146 (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, aux_sym_7527 (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, aux_sym_10106⟩ := hf.basis w hw
    filter_upwards [(sp.aux_sym_4531 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.aux_sym_2928 ▸ hf.low.1)
      (by have := aux_le_lem_923 hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => eventually_iff_of_filter_lem_2 hl.const b (J j).1, eventually_eq_of_filter_lem hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.aux_sym_1287 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 aux_sym_6438
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [aux_sym_6438, aux_sym_10106, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    aux_sym_3469 hl (z j) l l', (sp.aux_sym_1088 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.aux_sym_356 (hf.ne j), aux_lem_3395 sp hl hX] with i a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7
  refine ⟨hf.low, a2.trans hf.aux_sym_2928, ⟨j, l, l', h1, h2, by rw [a3, h3, aux_sym_6438]⟩, aux_sym_6135.mpr hf.branch, aux_sym_1912, ⟨?_, hf.aux_sym_3124.2⟩, a1⟩
  have := hf.aux_sym_3124.1
  rwa [AuxNs3805, ← a7] at this

end aux_sym_5167.AuxNs6225.AuxStruct29
