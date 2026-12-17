import Proofs.IntermediateField.IntermediateFieldNumberFieldLaurentIff2

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

theorem AuxNs6417 : auxDef_9759 := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.aux_lem_18928 f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.aux_lem_19810
  obtain ⟨t', n'⟩ := D.aux_lem_5547
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.aux_sym_2928.2.2 _ D.regular.1).2.2).and
    (D.aux_sym_2928.1.2 _ fun h => D.regular.1 (D.alg_hom_mem_lem_28 _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (aux_sym_1962 F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := aux_sym_1962 D.κ (D.ρ D.φ) m) (by omega)
  have key : W = aux_sym_1962 D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.aux_lem_18928 f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.aux_decl_130}) (D.ρ (f * D.aux_decl_130 ^ m)) :=
      D.swap.aux_lem_18928 (f * D.aux_decl_130 ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.aux_decl_130 ^ m).2, by simpa [AuxNs353.aux_decl_130, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.aux_lem_12347, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end aux_sym_5167.aux_sym_7962.Field
