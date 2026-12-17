import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.SubmoduleNs
open aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_sym_74 {D : aux_sym_4569 k F} (hD : 2 * (aux_sym_2928 k F : ℤ) - 1 ≤ D.degree) :
    (aux_sym_284 D : ℤ) + aux_sym_2928 k F = D.degree + 1 := by
  obtain ⟨ω, W, hW⟩ := linear_map_lem_14 (k := k) (F := F)
  have c := hW.aux_decl_273
  obtain ⟨t, ht, -⟩ := aux_sym_6047.ex (k := k) (F := F)
  have d := c.aux_sym_377.1
  have z : aux_sym_284 (W - D) = 0 := by
    have : (W - D).degree < 0 := by simp; omega
    rw [aux_sym_284, (IntermediateFieldValuationNs10.AuxNs4528.mk ht).aux_eq_lem_15831 this]
    simp
  have := c D
  rw [z] at this
  simpa using this

theorem approx {D E : aux_sym_4569 k F} (hE : E ≤ D) (h : 2 * (aux_sym_2928 k F : ℤ) - 1 ≤ E.degree) {α : aux_sym_360 k F → F}
    (hα : α ∈ aux_sym_7833 D) : ∃ x ∈ aux_sym_2217 D, (α - fun _ => x) ∈ aux_sym_7833 E := by
  have top := aux_eq_lem_14638 (aux_sym_74 h)
  have m : (⟨α, D, hα⟩ : aux_sym_4330 k F) ∈ aux_sym_6430 E := top ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := aux_sym_1025.1 m
  refine ⟨f, ?_, hf⟩
  change (fun _ => f) ∈ aux_sym_7833 D
  have e : (fun _ => f) = α - (α - fun _ => f) := by abel
  rw [e]
  exact sub_mem hα (aux_le_lem_10698 hE hf)

end aux_sym_5167.AuxNs99.SubmoduleNs

namespace aux_sym_5167.AuxNs99

theorem aux_lem_31360 (_h : AuxStruct298) : AuxNs1114 := by
  intro K L _ _ _ _ _ _
  exact ⟨fun D hD => SubmoduleNs.aux_sym_74 hD, fun D E hE h α hα => SubmoduleNs.approx hE h hα⟩

end aux_sym_5167.AuxNs99
