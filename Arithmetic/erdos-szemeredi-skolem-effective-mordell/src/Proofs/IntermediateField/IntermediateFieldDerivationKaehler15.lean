import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

open IntermediateField in
theorem aux_lem_2820 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}
    (h : auxDef_12956 k t) : auxDef_12956 k t⁻¹ := by
  have e : k⟮t⁻¹⟯ = k⟮t⟯ := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t))) ?_
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)
    rwa [inv_inv] at this
  refine ⟨fun ha => h.1 (IsAlgebraic.inv_iff.1 ha), ?_⟩
  rw [e]
  exact h.2

open KaehlerDifferential in
theorem aux_eq_lem_5297 {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (ht : t ≠ 0)
    (s : K) : (t ^ 2 * s) • D k K t⁻¹ = -(s • D k K t) := by
  rw [Derivation.leibniz_inv, smul_smul, mul_neg, neg_smul]
  congr 2
  field_simp

open IntermediateField KaehlerDifferential Module in
theorem aux_lem_12136 : auxDef_1220 := by
  unfold auxDef_1220 finrankSubalgebraDef
  intro h_step_7988 h_step_2609 h_step_23585 h_step_20507 h_step_11635 aux_sym_812 k K _ _ _ _
  have two : auxDef_3164 k K → FiniteDimensional k (aux_decl_512 k K) ∧
      ∀ A B : Subalgebra k K, AuxNs295 A B →
        FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (aux_decl_512 k K) := by
    intro hF
    obtain ⟨-, ⟨t, ht⟩, hbij⟩ := h_step_7988 k K hF.1
    have h_step_36891 : Transcendental k t := ht.1
    have aux_sym_9449 : t ≠ 0 := fun h => h_step_36891 (h ▸ isAlgebraic_zero)
    let f : K →ₗ[k] Ω[K⁄k] :=
      { toFun := fun s => s • D k K t
        map_add' := fun a b => add_smul a b _
        map_smul' := fun c a => by simp only [RingHom.id_apply]; exact smul_assoc c a _ }
    let e : K ≃ₗ[k] Ω[K⁄k] := LinearEquiv.ofBijective f (hbij t ht)
    let N : Submodule k K := (aux_decl_512 k K).comap (e : K →ₗ[k] Ω[K⁄k])
    have hmem : ∀ s, s ∈ N ↔ AuxNs1177 k t s ∧ AuxNs1177 k t⁻¹ (t ^ 2 * s) := by
      intro s
      rw [aux_sym_812 k K hF.1 t s ht, aux_sym_812 k K hF.1 t⁻¹ _ (aux_lem_2820 ht)]
      simp only [N, e, f, Submodule.mem_comap, aux_decl_512, Submodule.mem_iInf,
        aux_eq_lem_5297 aux_sym_9449, neg_mem_iff, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h => ⟨fun W hW _ => h W hW, fun W hW _ => h W hW⟩,
        fun h W hW => (W.mem_or_inv_mem t).elim (h.1 W hW) (h.2 W hW)⟩
    obtain ⟨φ⟩ := h_step_11635 k K hF.1 t N ht hmem
    have hfin : FiniteDimensional k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) :=
      (h_step_20507 k K hF.1 hF t h_step_36891).1
    let Ψ : aux_decl_512 k K ≃ₗ[k] Module.Dual k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) :=
      (e.ofSubmodules N (aux_decl_512 k K)
        (Submodule.map_comap_eq_of_surjective e.surjective _)).symm.trans φ
    have hreg : FiniteDimensional k (aux_decl_512 k K) := Ψ.symm.finiteDimensional
    have hrank : finrank k (aux_decl_512 k K) = finrank k (H (aux_sym_354 k t) (aux_sym_354 k t⁻¹)) :=
      Ψ.finrank_eq.trans Subspace.dual_finrank_eq
    refine ⟨hreg, fun A B hAB => ?_⟩
    obtain ⟨ψ⟩ := h_step_23585 k K hF.1 A B _ _ hAB (h_step_2609 k K hF.1 t h_step_36891).1
    exact ⟨ψ.symm.finiteDimensional, ψ.finrank_eq.trans hrank.symm⟩
  refine ⟨fun g => ⟨fun hg => ?_, fun hg => ?_⟩, two⟩
  · obtain ⟨⟨φ, hφ⟩, aux_sym_3246⟩ := hg
    obtain ⟨hφt, h_step_16012, aux_sym_398⟩ := aux_sym_3246 φ hφ
    have hF : auxDef_3164 k K := by
      refine ⟨⟨φ, hφt, h_step_16012⟩, fun x hx => ?_⟩
      by_contra aux_sym_8036
      push Not at aux_sym_8036
      refine (aux_sym_3246 x fun hx' => ?_).1 hx
      obtain ⟨c, hc⟩ := RingHom.mem_range.1 hx'
      exact aux_sym_8036 c hc
    refine ⟨hF, ?_⟩
    obtain ⟨_, hH⟩ := (two hF).2 _ _ (h_step_2609 k K hF.1 φ hφt).1
    obtain ⟨m, hm⟩ := ((h_step_20507 k K hF.1 hF φ hφt).2.and aux_sym_398).exists
    exact hH.symm.trans (Nat.add_left_cancel (hm.1.trans hm.2.symm))
  · obtain ⟨hF, hr⟩ := hg
    obtain ⟨-, hAB⟩ := two hF
    obtain ⟨t, h_step_36891, -⟩ := hF.1
    have aux_sym_10648 : ∀ φ : K, φ ∉ (algebraMap k K).range → Transcendental k φ :=
      fun φ hφ ha => by
      obtain ⟨c, hc⟩ := hF.2 φ ha
      exact hφ (RingHom.mem_range.2 ⟨c, hc⟩)
    refine ⟨⟨t, fun ht => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨c, hc⟩ := RingHom.mem_range.1 ht
      exact h_step_36891 (by rw [← hc]; exact isAlgebraic_algebraMap c)
    · have hφt := aux_sym_10648 φ hφ
      refine ⟨hφt, (h_step_7988 k K hF.1).1 φ hφt, ?_⟩
      obtain ⟨_, hH⟩ := hAB _ _ (h_step_2609 k K hF.1 φ hφt).1
      filter_upwards [(h_step_20507 k K hF.1 hF φ hφt).2] with m hm
      rw [← hr, ← hH]
      exact hm

end aux_sym_5167.AuxNs2369
