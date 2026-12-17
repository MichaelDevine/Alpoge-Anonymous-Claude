module
public import Proofs.IntermediateField.IntermediateFieldPolyTrace11

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs6018
open Polynomial IntermediateField Module Finset

theorem aux_lem_5960 : AuxNs3019.AuxNs6255.AuxNs6020 := by
  intro k K _ _ _ _ hK t ht
  have := aux_lem_8550 hK ht
  have aux_sym_9449 := aux_ne_zero_lem_1125 ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨h_step_36316, h_step_28397, h_step_37728⟩ := aux_lem_28923 ht
  have hb₀ : AuxNs4343 k t (h_step_36316 ∘ finCongr hm.symm) :=
    { integral := fun l => h_step_28397 _
      aux_sym_2770 := fun f hf => by
        obtain ⟨c, hc⟩ := h_step_37728 f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * h_step_36316 l).symm }
  obtain ⟨ω₁, h_step_39457⟩ := aux_exists_lem_407 ⟨_, hb₀⟩
  obtain ⟨ω₂, h_step_20694, h_step_36617⟩ := eq_of_finrank_alg_hom_lem_2 hK.2 ht hcard h_step_39457 0
  obtain ⟨ω, aux_sym_2099, h1, aux_sym_6778⟩ := trace_eq_zero_lem ht h_step_20694 0 h_step_36617
  have hli := aux_sym_2099.1.lin_indep_lem hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have h_step_24489 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => aux_sym_2099.1.aux_sym_2770 _ ((aux_sym_2099.1.integral l).mul (aux_sym_2099.1.integral l'))
  choose table htable using h_step_24489
  obtain ⟨D, hD⟩ := aux_lem_21649 ht
  let 𝓑 : AuxNs143 k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => auxDef_10480 k t (ω l)
      fld_2087 := by rw [hb]; exact h1
      d_zero := by simp only [h1, aux_eq_zero_lem_1026]
      d_pos := fun l hl => aux_sym_2099.lt_of_finrank_alg_hom_lem hK.2 ht hcard h1 hl
      aux_sym_4869 := fun l hl => by rw [hb]; exact aux_sym_6778 l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      poly_fld_10 := fun l l' a ha => by
        refine aux_sym_2099.poly_le_of_finrank_alg_hom_lem hK.2 ht hcard (table l l')
          (D := auxDef_10480 k t (ω l) + auxDef_10480 k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (aux_lem_29392 aux_sym_9449 (aux_sym_2099.1.integral l)).mul
          (aux_lem_29392 aux_sym_9449 (aux_sym_2099.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      aux_sym_1202 := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      fld_969 := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := aux_sym_2099.1.aux_sym_2770 f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := aux_sym_2099.poly_aeval_eq_of_finrank_lem hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end AuxNs3019.AuxNs6255.AuxNs6018
