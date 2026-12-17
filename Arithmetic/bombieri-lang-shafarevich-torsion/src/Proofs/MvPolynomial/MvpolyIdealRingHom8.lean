module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs
public import Proofs.MvPolynomial.MvpolyPolyMatrix11

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299

open MvPolynomial

noncomputable abbrev idealDef_68 : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  aux_sym_6678 _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  fld_2844 _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  aux_sym_4722 _ _ := zero_mem _
  Δ _ := 1
  fld_2181 _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  matrix_fld_6 _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def aux_sym_7209 : idealDef_68.AuxNs5676 (aux_decl_61 k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  mvpoly_alg_hom_fld := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  aux_sym_2146 := (renameEquiv ℤ _).surjective
  fld_1298 := (renameEquiv k _).surjective
  ring_hom_fld_8 := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  ring_hom_fld := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  fld_2137 G := map_rename _ _ G
  aux_sym_3218 d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : idealDef_68.aux_sym_257 = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  aux_sym_7810 _ _ := ()
  frame_eq _ _ := by simp
  aux_sym_3578 _ := (map_one _).symm
  fld_1176 φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := of_mvpoly_ring_hom_lem_12 k x
  regular x _ _ := ⟨of_mvpoly_ring_hom_lem_18 k _, (), by simp⟩

end aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299
