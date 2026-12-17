import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω}

private def algHomDef_209 (C : AuxNs409 L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : AuxNs1877 Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.aux_sym_1933 γ c

private theorem of_alg_hom_lem_32 (hC : AuxNs2638) (hD : algHomDef_105) (C : AuxNs409 L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : aux_sym_9762 Ω F) (hy : y.aux_decl_218 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.aux_sym_166 (algHomDef_209 C γ)
    y'.aux_decl_218 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.fld_2163 Ω F F (algHomDef_209 C γ) y
  have hσ : ∀ f, (algHomDef_209 C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (algHomDef_209 C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, h_step_9499⟩ := hD Ω F C.X y
  obtain ⟨-, -, h_step_15868⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.aux_sym_166 (algHomDef_209 C γ) from rfl, h1]
    exact (y.aux_iff_lem_967 hx0).1 hy
  · set v := y.val C.X.x
    have he : y.aux_decl_218 1 (C.X.x - algebraMap Ω F v) := y.aux_sym_1310 hC.aux_sym_7926 hy
    have aux_sym_8036 : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have h_step_26621 : 1 ≤ y.aux_sym_61 (C.X.x - algebraMap Ω F v) := (y.aux_iff_lem_967 aux_sym_8036).1 he
    have aux_sym_4336 : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.aux_sym_61 ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← aux_sym_4336]; omega
    have aux_sym_4717 : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.aux_sym_1933, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, aux_sym_4717] at h2
    have h3 : y'.aux_sym_61 ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.aux_sym_166 (algHomDef_209 C γ) from rfl, h2]; exact h0
    rw [h_step_15868 1 (-γ v) one_ne_zero h3, show y' = y.aux_sym_166 (algHomDef_209 C γ) from rfl, h2,
      ← h_step_9499 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem aux_lem_23636 : auxDef_3698 := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.aux_decl_218 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h_step_15471, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨h_step_51736, hK', hv'⟩ := of_alg_hom_lem_32 hC hD C γ y hy0 (Finsupp.mem_support_iff.mp h_step_15471)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', h_step_51736⟩, rfl⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
