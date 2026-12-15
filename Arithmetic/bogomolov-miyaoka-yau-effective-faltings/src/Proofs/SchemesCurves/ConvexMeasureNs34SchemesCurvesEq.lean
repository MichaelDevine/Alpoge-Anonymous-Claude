import Proofs.SchemesCurves.ParshinSchemeExistsPred4

noncomputable section

namespace Arithmetic2.Parshin.ConvexMeasureNs34

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem schemes_curves_eq_of_inj_lem_6 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem ideal_deriv_prop_of_coprime_lem {O : Type} [CommRing O] (b : O[X])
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

theorem schemes_curves_le_of_lin_indep_lem (hb : CoreArithmeticStruct334) (C : SmoothCurve ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : IsFunctionField ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ core_arithmetic_eq_lem_2900 ℚ K) : 3 ≤ C.genus := by
  have hfg := hb.val_fld_2050
  have : FiniteDimensional ℚ (core_arithmetic_eq_lem_2900 ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (core_arithmetic_eq_lem_2900 ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : core_arithmetic_eq_lem_2900 ℚ K)) :=
      LinearIndependent.of_comp (core_arithmetic_eq_lem_2900 ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (core_arithmetic_eq_lem_2900 ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.val_fld_3788 ℚ C.field K e _).1 hK'
  have h_mem_hyp_1704 := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold SmoothCurve.genus
  rw [hw, h_mem_hyp_1704.2]
  exact h3

theorem schemes_curves_eq_lem_1294 : IsSchemesCurvesEqPred284 := by
  intro hb h_step_hyp_260 h_step_hyp_18522 h_step_hyp_37012 h_cont_hyp_124
  obtain ⟨O, h_step_hyp_16378, a, hO, h2, h_step_hyp_18768, IsPolyCoeffNatDegLePred6, h_le_hyp_10260, hsq, h_step_hyp_18010, hunr, hcop, witt_subspace_prop_of_mvpoly_poly_lem_138, hc0, hc1⟩ := h_step_hyp_37012
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    h_step_hyp_18522 (a.map O.subtype) h_le_hyp_10260 (by rw [h_step_hyp_18768.natDegree_map, IsPolyCoeffNatDegLePred6])
  have hn1 : SchemesCurvesStruct196 O x a := h_step_hyp_260 ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [h_step_hyp_18768.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : SchemesCurvesStruct196 O x⁻¹ a.reverse := h_step_hyp_260 ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← schemes_curves_eq_of_inj_lem_6 hinj]; exact hdr) h_step_hyp_18010
    ⟨0, by rw [coeff_zero_reverse, h_step_hyp_18768.leadingCoeff]; exact isUnit_one⟩
    (ideal_deriv_prop_of_coprime_lem _ hcop)
  obtain ⟨C, 𝒳, h_mem_hyp_1302, t, i, ⟨e⟩, hiff⟩ := h_cont_hyp_124 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, h_mem_hyp_1302, t, i, hO, schemes_curves_le_of_lin_indep_lem hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨h_ne_zero_hyp_1604, h_le_hyp_11460⟩ ⟨h_le_hyp_13298, h_deriv_le_hyp_2⟩
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138 k c h_ne_zero_hyp_1604 h_le_hyp_11460, witt_subspace_prop_of_mvpoly_poly_lem_138 k d h_le_hyp_13298 h_deriv_le_hyp_2]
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

end Arithmetic2.Parshin.ConvexMeasureNs34
