import Proofs.SchemesCurves.SchemesCurvesNs906MatrixLinearEq

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
open CategoryTheory AlgebraicGeometry MvPolynomial CoreArithmeticNs2522

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : SchemesCurvesNs446 (Ideal.span {f}))
  {F : Type} [Field F]

private theorem schemes_curves_eq_zero_lem_128 (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) (c • fun i => a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k) =
      eval₂Hom (a.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) (fun i => a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.polynomial_rings_le_lem_78 k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [PolynomialRingsNs410.schemes_curves_eq_of_mvpoly_poly_lem_94 hf, ← h, mul_zero]

private theorem schemes_curves_exists_lem_106 (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, IsCoeffNeZeroPred4 M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.artin_galois_eq_lem_7100 k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.artin_galois_eq_lem_7100 k) Q hr)
  refine ⟨a.hom.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C), fun i => a.hom (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem mvpoly_poly_exists_lem_32 (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.artin_galois_eq_lem_7100 k = Spec.map (CommRingCat.ofHom b) ≫ M.artin_galois_eq_lem_7100 l) :
    ∃ t : F, ∀ i, a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) = t * b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.artin_galois_eq_lem_7100 l ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange := by
      show M.artin_galois_eq_lem_7100 l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.artin_galois_eq_lem_7100 k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have h_mem_hyp_2002 : M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact h_mem_hyp_2002 (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l).comp C)) ((b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X k)))⁻¹ • fun i => b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X i)))
  have h_step_hyp_46422 : ∀ i, ψ (X i) = (b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X k)))⁻¹ * b (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 l (X i)) := fun i => by simp [ψ]
  have h_sum_hyp_360 : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from schemes_curves_eq_zero_lem_128 M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [h_step_hyp_46422]; exact inv_mul_cancel₀ hw) h_sum_hyp_360
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', h_step_hyp_46422])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.artin_galois_eq_lem_7100 k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', h_step_hyp_46422]⟩

theorem points_2 : PointBounds := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨schemes_curves_exists_lem_106 M Q, fun e y h_step_hyp_38968 => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := h_step_hyp_38968
  have hy' : y = (u : F) • fun i => a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.prop_fld_1554, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact schemes_curves_eq_zero_lem_128 M hf a u
  · rw [hQ, Category.assoc, M.prop_fld_1150, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', h_step_hyp_29256⟩ := h'
    constructor
    · intro h_step_hyp_2524
      obtain ⟨t, ht⟩ := mvpoly_poly_exists_lem_32 M hf a' a (hQ'.symm.trans (h_step_hyp_2524.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [h_step_hyp_29256, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := h_step_hyp_29256 k'
        rw [zero_smul, Pi.zero_apply, M.prop_fld_1554, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k' (X i)) = t * (u * a (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))) := fun i =>
        (h_step_hyp_29256 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesNs906
