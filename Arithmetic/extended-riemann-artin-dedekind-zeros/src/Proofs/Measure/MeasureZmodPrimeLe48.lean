module
public import Proofs.Measure.MeasurableMeasureZmod41

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_10207.AuxNs4689

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

theorem dist_le_of_zmod_finset_lem_3 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : NnrealStruct2 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → AuxNs269)
    (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : measurableDef L B) (s : AuxNs269) :
    ∃ u : ℕ → AuxNs269,
      dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) Z s)
          (zmodDef_156 S L B Z s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ^ 2 ≤ aux_decl_862 p r n ∧
      dist (zmodFinsetDef_15 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
          (zmodDef_156 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ aux_sym_312 p N (fun _ => (0 : W.M.F)) (s.aux_sym_205 p)) ^ 2 ≤ aux_decl_862 p r n := by
  obtain ⟨u, hu⟩ := zmod_dist_le_of_finset_lem S hW hn hp hrp L hN ℓ hℓ hB s
  have aux_sym_5944 : AuxNs2909 Z := AuxNs2909.aux_decl_90 (E := Z) (E' := Z₁) h_step_50207
  have h_step_44884 : AuxNs2909 (fun ω => Z ω + Z₁ ω) := AuxNs2909.aux_decl_90 (AuxNs2909.aux_lem_5600 (E := Z) (E' := Z₁) h_step_50207 id)
  exact ⟨u, hu Z aux_sym_5944, hu _ h_step_44884⟩

end aux_sym_10207.AuxNs4689
