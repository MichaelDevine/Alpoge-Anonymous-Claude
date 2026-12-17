import Proofs.Scheme.SchemeMvpolyIdeal11

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6347
open CategoryTheory AlgebraicGeometry MvPolynomial AuxNs4304

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : AuxNs3132 (Ideal.span {f}))
  {F : Type} [Field F]

private theorem eval_eq_zero_of_ring_hom_lem_3 (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.aux_sym_8476 k).comp C)) (c • fun i => a (M.aux_sym_8476 k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.aux_sym_8476 k) =
      eval₂Hom (a.comp ((M.aux_sym_8476 k).comp C)) (fun i => a (M.aux_sym_8476 k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.aux_sym_597 k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [aux_sym_1701.eval_eq_of_mvpoly_ring_hom_lem_19 hf, ← h, mul_zero]

private theorem exists_of_scheme_lem_3 (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, auxDef_1945 M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.aux_sym_7565 k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.aux_sym_7565 k) Q hr)
  refine ⟨a.hom.comp ((M.aux_sym_8476 k).comp C), fun i => a.hom (M.aux_sym_8476 k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem aux_lem_4793 (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.aux_sym_7565 k = Spec.map (CommRingCat.ofHom b) ≫ M.aux_sym_7565 l) :
    ∃ t : F, ∀ i, a (M.aux_sym_8476 k (X i)) = t * b (M.aux_sym_8476 l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.aux_sym_8476 l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.aux_sym_7565 l ⁻¹ᵁ (M.aux_sym_7565 k).opensRange := by
      show M.aux_sym_7565 l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.aux_sym_7565 k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have h_step_25680 : M.aux_sym_8476 l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact h_step_25680 (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.aux_sym_8476 l).comp C)) ((b (M.aux_sym_8476 l (X k)))⁻¹ • fun i => b (M.aux_sym_8476 l (X i)))
  have h_step_41002 : ∀ i, ψ (X i) = (b (M.aux_sym_8476 l (X k)))⁻¹ * b (M.aux_sym_8476 l (X i)) := fun i => by simp [ψ]
  have h_step_54689 : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from eval_eq_zero_of_ring_hom_lem_3 M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [h_step_41002]; exact inv_mul_cancel₀ hw) h_step_54689
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', h_step_41002])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.aux_sym_7565 k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', h_step_41002]⟩

theorem aux_decl_252 : AuxNs395 := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨exists_of_scheme_lem_3 M Q, fun e y h_step_34435 => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := h_step_34435
  have hy' : y = (u : F) • fun i => a (M.aux_sym_8476 k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.aux_sym_8476 k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.fld_1987, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact eval_eq_zero_of_ring_hom_lem_3 M hf a u
  · rw [hQ, Category.assoc, M.fld_1467, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', h_step_25842⟩ := h'
    constructor
    · intro h_step_2166
      obtain ⟨t, ht⟩ := aux_lem_4793 M hf a' a (hQ'.symm.trans (h_step_2166.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [h_step_25842, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := h_step_25842 k'
        rw [zero_smul, Pi.zero_apply, M.fld_1987, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.aux_sym_8476 k' (X i)) = t * (u * a (M.aux_sym_8476 k (X i))) := fun i =>
        (h_step_25842 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end aux_sym_5167.aux_sym_6953.AuxNs4104.AuxNs6347
