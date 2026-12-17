module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4504
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_8170 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q,
      AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω)) →
      (E.ℛ.aux_sym_3555 F.y F.q X₀, E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀) ∈ auxDef_2511 E.ℛ E.g ∧
        AuxNs2807 E.w.toExt {E.ℛ.aux_sym_3555 F.y F.q X₀, E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀} {F.aux_sym_7479, finsetDef_124 F} := by
  intro κ
  obtain ⟨c2, h2⟩ := AuxNs4475.aux_le_lem_1625 (L := L)
  obtain ⟨aux_sym_10146, h3⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_6974 (L := L)
  refine ⟨max c2 aux_sym_10146, fun E hE F _ X₀ hU => ?_⟩
  have aux_sym_2947 : E.AuxNs149 c2 := hE.mono (le_max_left _ _)
  have aux_sym_3652 : E.AuxNs149 aux_sym_10146 := hE.mono (le_max_right _ _)
  have h_step_2415 : E.AuxNs2627 F.m F.aux_decl_54 F.q := (h3 E aux_sym_3652 F).1 F.aux_decl_54 (by simp) F.q (by simp)
  have hy₁ : E.AuxNs2627 F.m F.y F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.y F.aux_lem_28378 F.aux_lem_17850 F.aux_le_lem_7833
  have hs₁ : E.AuxNs2627 F.m F.s F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.s F.aux_lem_1448 F.aux_lem_17850 F.aux_le_lem_7833
  obtain ⟨hX, hXs, -⟩ := (aux_sym_3104 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω)).1 hU
  obtain ⟨h_step_6856, -⟩ := (aux_iff_lem_1763 (E := F.aux_sym_2741)).1 hXs
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 F.m a q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have hfix : ∀ a : aux_sym_4209 L, E.AuxNs2627 F.m a F.q₁ →
      aux_sym_34 (fun ω j => F.aux_sym_2741 j ω) (aux_sym_4518 Finset.univ fun j => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 j)) := fun a ha =>
    AuxNs205.aux_lem_6628 hXs _ (fun j => E.ℛ.aux_sym_3123 (F.aux_sym_2741 j) (aux_sym_939 ha) ha.2.2.2.2 (h_step_6856 j))
      (fun j => E.ℛ.fix (F.aux_sym_2741 j) (aux_sym_939 ha) ha.2.2.2.2 (h_step_6856 j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.aux_decl_54, X₀, F.fld_1701, F.m_le_n, F.aux_lem_28378.2.2.2.1, h_step_2415.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine AuxNs2966.aux_lem_21799 hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (aux_sym_939 F.aux_lem_28378) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (aux_sym_939 h_step_2415) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs4504

end
