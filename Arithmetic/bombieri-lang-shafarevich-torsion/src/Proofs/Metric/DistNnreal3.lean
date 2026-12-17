import Proofs.General.AuxLemmas597
import Proofs.General.AuxLemmas433

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 aux_sym_387)
open aux_sym_5167.E (auxDef_263 aux_sym_10349 auxDef_1178)
open aux_sym_4249 aux_sym_4249.AuxNs1028

private theorem aux_lem_12658 {σ : Type} [Fintype σ] (Z : σ → auxDef_263) : aux_sym_10349 Z Z 0 := by
  simp [aux_sym_10349, aux_sym_1256.aux_sym_297]

private theorem aux_lem_3106 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263)
    (aux_sym_5944 : ∀ α, aux_sym_1256.Loc (Z α)) (β : τ) : aux_sym_1256.Loc (aux_sym_387 φ Z β) :=
  (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp fun v => φ v β

theorem aux_lem_9506 : auxDef_1165 := by
  intro X _ _ _ σ _ Z pt aux_sym_5944
  obtain ⟨-, -, -, -, h_step_23605, -, -, -, -, h_step_54579, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_34248, h_step_47995,
    -, -, -, -, -⟩ := E.AuxStruct286.aux_sym_8572.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact aux_lem_12658 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : aux_sym_10349 (auxDef_1178 g (auxDef_1178 g' Z)) (auxDef_1178 g (aux_sym_387 φ' Z)) p' :=
        h_step_54579 _ _ _ g (fun α => (aux_sym_5944 α).aux_decl_574 g') (aux_lem_3106 φ' Z aux_sym_5944) hg'
      have h2 : aux_sym_10349 (aux_sym_387 φ' (auxDef_1178 g Z)) (aux_sym_387 φ' (aux_sym_387 φ Z)) p :=
        h_step_23605 (auxDef_1178 g Z) (aux_sym_387 φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact h_step_47995 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ aux_sym_2431 ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • aux_sym_2431) aux_sym_2431 ≤ dist (g • aux_sym_2431) (g • pt) + (dist (g • pt) pt + dist pt aux_sym_2431) :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist aux_sym_2431 pt + (dist (g • pt) pt + dist pt aux_sym_2431) := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt aux_sym_2431 := by rw [dist_comm aux_sym_2431 pt]; linarith

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
