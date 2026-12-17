import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule10
import Proofs.Derivation.DerivationRingHomAlgHomEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs395

open Module IntermediateField

namespace AuxNs4214

theorem alg_hom_eq_lem_241 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsAlgClosed Ω]
    {t : F} (h : IsAlgebraic Ω t) : ∃ c, algebraMap Ω F c = t := by
  have : Algebra.IsAlgebraic Ω Ω⟮t⟯ := isAlgebraic_adjoin_simple h.isIntegral
  have ht : t ∈ (⊥ : IntermediateField Ω F) :=
    eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮t⟯ ▸ mem_adjoin_simple_self Ω t
  exact mem_bot.1 ht

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [AuxNs699 Ω F]

theorem aux_le_lem_4375 (cl : AuxNs2638) (X : Frame Ω F) {q₁ q₂ : F} (h₁ : q₁ ∈ aux_sym_2217 Ω X.K)
    (h₂ : q₂ ∈ aux_sym_2217 Ω X.K) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (aux_decl_448 Ω (q₂ / q₁)).aux_sym_5160 ≤ 2 * (aux_sym_2928 Ω F : ℤ) - 2 := by
  classical
  rw [cl.aux_sym_3971] at h₁ h₂
  have aux_sym_8921 : (X.K + aux_decl_448 Ω q₁).aux_sym_377 = 2 * (aux_sym_2928 Ω F : ℤ) - 2 := by
    rw [AuxNs84.aux_lem_25787, cl.fld_1093 Ω F X, cl.fld_2902 Ω F q₁ hq₁, add_zero]
  have ht : q₂ / q₁ ≠ 0 := div_ne_zero hq₂ hq₁
  have aux_sym_2202 : ∀ P : aux_sym_9762 Ω F, max 0 (-(aux_decl_448 Ω (q₂ / q₁) P)) ≤ (X.K + aux_decl_448 Ω q₁) P := fun P => by
    have a₁ := (P.aux_iff_lem_967 hq₁).1 (h₁ P)
    have a₂ := (P.aux_iff_lem_967 hq₂).1 (h₂ P)
    rw [Finsupp.add_apply, aux_sym_171 cl.fld_2726 hq₁, aux_sym_171 cl.fld_2726 ht,
      P.aux_eq_lem_10546 cl.aux_sym_7194 hq₂ hq₁]
    omega
  rw [← aux_sym_8921]
  unfold AuxNs84.aux_sym_5160 AuxNs84.aux_sym_377
  rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ fun _ _ => by simp,
    Finsupp.sum_of_support_subset _ Finset.subset_union_right _ fun _ _ => rfl]
  exact Finset.sum_le_sum fun P _ => aux_sym_2202 P

end AuxNs4214

theorem aux_lem_30690 : auxDef_5094 := by
  intro aux_sym_6199 _ form g hg Ω F _ _ _ _ hG
  have := hG.aux_sym_5632
  have := hG.aux_sym_5632.fld_78
  have cl := aux_sym_6199.aux_sym_5632
  obtain ⟨-, h_step_26873, -⟩ := form g hg Ω F hG
  obtain ⟨x, hxU, hxc⟩ : ∃ x ∈ aux_sym_10631 Ω F, ∀ c : Ω, x ≠ algebraMap Ω F c := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, -⟩ := hG.aux_sym_5632.aux_sym_1031
    have hle : Submodule.span Ω (aux_sym_10631 Ω F : Set F) ≤ LinearMap.range (Algebra.linearMap Ω F) :=
      Submodule.span_le.2 fun u hu => by
        obtain ⟨c, hc⟩ := h u hu
        exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hle (h_step_26873 ▸ Submodule.mem_top : y ∈ Submodule.span Ω (aux_sym_10631 Ω F : Set F))
    exact hy (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := cl.aux_sym_4124 Ω F x hxc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have hst := AuxNs4214.of_complex_lem_321 cl X hxU
  have h_step_12771 := cl.aux_sym_3234 Ω F X 0
  rw [sub_zero, show (0 : AuxNs84 Ω F).aux_sym_377 = 0 from Finsupp.sum_zero_index, hG.aux_sym_9579] at h_step_12771
  have hdim : 2 ≤ finrank Ω (aux_sym_2217 Ω X.K) := by omega
  have := cl.fld_1753 Ω F X.K
  have aux_sym_8036 : aux_sym_2217 Ω X.K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Submodule.exists_mem_ne_zero_of_ne_bot aux_sym_8036
  obtain ⟨q₁, h_step_3554, h_step_28181, h_step_3530⟩ :=
    AuxNs4214.mem_of_submodule_lem_115 h_step_26873 hst (W := ⊥) aux_sym_6589 (by rwa [Submodule.mem_bot])
  have h_step_43705 : q₁ ≠ 0 := by rwa [Submodule.mem_bot] at h_step_3530
  obtain ⟨v', hv', h_step_52554⟩ : ∃ v ∈ aux_sym_2217 Ω X.K, v ∉ Submodule.span Ω {q₁} := by
    by_contra h
    push Not at h
    have := (Submodule.finrank_mono h).trans (finrank_span_singleton h_step_43705).le
    omega
  obtain ⟨q₂, h_step_15786, h_step_31546, h_step_11060⟩ := AuxNs4214.mem_of_submodule_lem_115 h_step_26873 hst hv' h_step_52554
  have h_step_21086 : q₂ ≠ 0 := fun h => h_step_11060 (h ▸ Submodule.zero_mem _)
  have hnc : ∀ c : Ω, q₂ / q₁ ≠ algebraMap Ω F c := fun c hc => by
    rw [div_eq_iff h_step_43705] at hc
    apply h_step_11060
    rw [hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨q₂ / q₁, div_mem h_step_15786 h_step_3554, fun halg => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := AuxNs4214.alg_hom_eq_lem_241 halg
    exact hnc c hc.symm
  · have hb := AuxNs4214.aux_le_lem_4375 cl X h_step_28181 h_step_31546 h_step_43705 h_step_21086
    rw [(cl.aux_sym_5160 Ω F _ hnc).2, hG.aux_sym_9579] at hb
    omega

end aux_sym_5167.AuxNs6291.AuxNs395
