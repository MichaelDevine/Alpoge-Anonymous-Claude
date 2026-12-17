import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurent7
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurent2
import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentMem2

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field
open AuxNs3968 AuxNs3968.AuxNs204

theorem aux_lem_27946 : auxDef_5646 := by
  intro c pl gp ge aux_sym_5923 aux_sym_3558 ex F K _ _ _ _ g D j hg hj
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hE⟩ := ex F K g D j hj
  replace hE : D.AuxNs562 j Φ τ j' := hE
  have := (aux_sym_5923 F K g D).1
  obtain ⟨h1, h2, -⟩ := gp F K g j D.aux_sym_2928.1 hj.1
  obtain ⟨h_step_48525, h2', -⟩ := gp _ _ g j' D.aux_sym_2928.2 hj'
  have hA := laurent_alg_hom_of_subalgebra_lem hΦ h1
  obtain ⟨C, hC, -, e⟩ := (c.aux_sym_10313.aux_sym_9094 F g _).1 hA.1 hA.2
  have off : ∀ y ∈ C.ring, ∃ f, laurentAlgHomDef_5 j f ∧ y = Φ (j f) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := e ▸ hy
    obtain ⟨f, hf, rfl⟩ := ((pl F K g j D.aux_sym_2928.1 hj.1).1 x).1 hx
    exact ⟨f, hf, rfl⟩
  obtain ⟨C₀, h₀, e₀, -⟩ := c.model D.O F g C hg hC
    (fun d hd => e ▸ hE.aux_lem_5575 c pl gp aux_sym_5923 aux_sym_3558 hΦ hτ hj.1 hj' hd.1) fun h _ => by
      obtain ⟨f, hf, e⟩ := off _ (Algebra.subset_adjoin ⟨h, rfl⟩)
      exact e ▸ hE.aux_lem_11091 aux_sym_5923 hf
  refine ⟨C₀, μ, Φ, h₀, of_ring_hom_alg_hom_lem_10 (F := F) c ge τ hτ C₀ h₀ ?_ ?_, hΦ, (e₀.trans e).symm⟩
  · rw [e₀, e]
    exact IsIntegrallyClosed.of_equiv (Φ.subalgebraMap (regularOff_2 j)).toRingEquiv
  · have aux_sym_6589 := ((c.aux_sym_10313.aux_sym_9134 _ g C₀ h₀).2.2.2.2.2.1 _ τ).1
    have hB := (c.aux_sym_10313.aux_sym_9094 D.κ g _).2 _ aux_sym_6589 rfl
    rwa [eq_of_laurent_subalgebra_lem (A := (C₀.map τ).ring) (Algebra.adjoin_le ?_) ⟨hB.1, hB.2.1⟩ h_step_48525]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, e⟩ := off _ (e₀.le (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact hE.aux_mem_lem_23 aux_sym_5923 hτ hf e

end aux_sym_5167.aux_sym_7962.Field
