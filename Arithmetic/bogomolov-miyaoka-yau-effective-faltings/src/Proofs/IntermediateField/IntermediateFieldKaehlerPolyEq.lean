import Proofs.Scheme.SchemeIntermediateFieldDerivation6

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs112

open AuxNs2369 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem eq_of_poly_ring_hom_lem_4 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem poly_ideal_lem_2 {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem le_of_lin_indep_alg_hom_lem (hb : AuxStruct230) (C : AuxNs2369 ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : auxDef_3164 ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ aux_decl_512 ℚ K) : 3 ≤ C.aux_sym_2928 := by
  have hfg := hb.aux_sym_3531
  have : FiniteDimensional ℚ (aux_decl_512 ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (aux_decl_512 ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : aux_decl_512 ℚ K)) :=
      LinearIndependent.of_comp (aux_decl_512 ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (aux_decl_512 ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.aux_sym_6312 ℚ C.field K e _).1 hK'
  have h_step_21196 := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold AuxNs2369.aux_sym_2928
  rw [hw, h_step_21196.2]
  exact h3

theorem aux_lem_10475 : auxDef_9434 := by
  intro hb h_step_206 h_step_16375 h_step_32697 h_step_27705
  obtain ⟨O, h_step_14422, a, hO, h2, h_step_16576, aux_sym_8921, h_step_36574, hsq, h_step_15916, hunr, hcop, aux_sym_5102, hc0, hc1⟩ := h_step_32697
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    h_step_16375 (a.map O.subtype) h_step_36574 (by rw [h_step_16576.natDegree_map, aux_sym_8921])
  have hn1 : DerivationPolyAlgHomStruct O x a := h_step_206 ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [h_step_16576.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : DerivationPolyAlgHomStruct O x⁻¹ a.reverse := h_step_206 ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← eq_of_poly_ring_hom_lem_4 hinj]; exact hdr) h_step_15916
    ⟨0, by rw [coeff_zero_reverse, h_step_16576.leadingCoeff]; exact isUnit_one⟩
    (poly_ideal_lem_2 _ hcop)
  obtain ⟨C, 𝒳, h_step_15878, t, i, ⟨e⟩, hiff⟩ := h_step_27705 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, h_step_15878, t, i, hO, le_of_lin_indep_alg_hom_lem hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨h_step_43986, h_step_41168⟩ ⟨h_step_47959, h_step_54728⟩
    rw [aux_sym_5102 k c h_step_43986 h_step_41168, aux_sym_5102 k d h_step_47959 h_step_54728]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end aux_sym_5167.AuxNs6225.AuxNs112
