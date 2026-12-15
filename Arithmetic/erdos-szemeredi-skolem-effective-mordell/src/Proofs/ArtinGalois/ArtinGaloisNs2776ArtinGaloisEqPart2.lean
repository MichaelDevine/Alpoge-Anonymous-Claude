module
public import Proofs.ArtinGalois.ArtinGaloisNs2776ArtinGaloisSum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs2776
open Polynomial IntermediateField Module Finset

theorem artin_galois_eq_lem_1848 : Corollaries.Curves.ArtinGaloisNs2778 := by
  intro k K _ _ _ _ hK t ht
  have := artin_galois_finite_lem_32 hK ht
  have matrix_linear_exists_lem_1318 := matrix_linear_ne_zero_lem_824 ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨h_step_hyp_41136, h_step_hyp_32194, h_submodule_hyp_48⟩ := matrix_linear_eq_of_lin_indep_lem_42 ht
  have hb₀ : MatrixLinearNs1742 k t (h_step_hyp_41136 ∘ finCongr hm.symm) :=
    { integral := fun l => h_step_hyp_32194 _
      matrix_linear_eq_zero_of_matrix_sum_lem := fun f hf => by
        obtain ⟨c, hc⟩ := h_submodule_hyp_48 f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * h_step_hyp_41136 l).symm }
  obtain ⟨ω₁, h_step_hyp_44682⟩ := matrix_linear_prop_lem_1764 ⟨_, hb₀⟩
  obtain ⟨ω₂, h_step_hyp_23376, h_le_hyp_10270⟩ := artin_galois_eq_of_finrank_card_lem hK.2 ht hcard h_step_hyp_44682 0
  obtain ⟨ω, artin_galois_exists_of_submodule_matrix_lem, h1, matrix_linear_mem_lem_1702⟩ := artin_galois_eq_zero_lem_48 ht h_step_hyp_23376 0 h_le_hyp_10270
  have hli := artin_galois_exists_of_submodule_matrix_lem.1.nat_deg_eq_of_lin_indep_deriv_lem hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have h_exists_hyp_210 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => artin_galois_exists_of_submodule_matrix_lem.1.matrix_linear_eq_zero_of_matrix_sum_lem _ ((artin_galois_exists_of_submodule_matrix_lem.1.integral l).mul (artin_galois_exists_of_submodule_matrix_lem.1.integral l'))
  choose table htable using h_exists_hyp_210
  obtain ⟨D, hD⟩ := artin_galois_eq_lem_6786 ht
  let 𝓑 : CombinatoricsGraphNs10 k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => IsMatrixLinearExistsPred462 k t (ω l)
      prop_fld_1652 := by rw [hb]; exact h1
      d_zero := by simp only [h1, matrix_linear_eq_zero_lem_784]
      d_pos := fun l hl => artin_galois_exists_of_submodule_matrix_lem.artin_galois_lt_of_finrank_card_lem hK.2 ht hcard h1 hl
      prod_mem_lem_156 := fun l hl => by rw [hb]; exact matrix_linear_mem_lem_1702 l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      nat_deg_ne_zero_fld := fun l l' a ha => by
        refine artin_galois_exists_of_submodule_matrix_lem.nat_deg_le_of_finrank_card_lem hK.2 ht hcard (table l l')
          (D := IsMatrixLinearExistsPred462 k t (ω l) + IsMatrixLinearExistsPred462 k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (matrix_linear_prop_lem_2246 matrix_linear_exists_lem_1318 (artin_galois_exists_of_submodule_matrix_lem.1.integral l)).mul
          (matrix_linear_prop_lem_2246 matrix_linear_exists_lem_1318 (artin_galois_exists_of_submodule_matrix_lem.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      artin_galois_eq_lem_924 := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      prop_fld_716 := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := artin_galois_exists_of_submodule_matrix_lem.1.matrix_linear_eq_zero_of_matrix_sum_lem f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := artin_galois_exists_of_submodule_matrix_lem.sum_eq_of_finrank_card_lem_2 hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end Corollaries.Curves.ArtinGaloisNs2776
