import Proofs.General.AuxLemmas735

noncomputable section

namespace aux_sym_5167.AuxNs4944

open aux_sym_5167.AuxNs4562

namespace AuxNs3887

variable {N r n : ℕ}

theorem aux_bijective_lem_2 (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (aux_sym_6589 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v aux_sym_6589 using aux_sym_6589
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (aux_sym_6589 _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (aux_sym_6589 _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem aux_decl_377 (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (aux_sym_6589 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (aux_bijective_lem_2 A B hrn hA aux_sym_6589)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end AuxNs3887

theorem AuxNs3887 : complexDerivDef := by
  intro N r n F ζ y₀ W₀ hrn h_step_44149 hy₀ hF hζ hsurj aux_sym_6589
  obtain ⟨Φ, h_step_8332⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have h_step_12080 : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [h_step_8332]
  have h_step_21938 : ContDiffOn ℂ 1 Φ W₀ := h_step_8332 ▸ hF.prodMk hζ
  have h_step_15967 : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => h_step_21938.contDiffAt (h_step_44149.mem_nhds hy)
  have h_step_16912 : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [h_step_8332]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (h_step_44149.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (h_step_44149.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', h_step_43071⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [h_step_16912 y₀ hy₀]
    exact AuxNs3887.aux_decl_377 _ _ hrn hsurj aux_sym_6589
  have h_step_6692 : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [h_step_43071]
    exact ((h_step_15967 y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (h_step_15967 y₀ hy₀).toOpenPartialHomeomorph Φ h_step_6692 one_ne_zero with h_step_49467
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with h_step_19561
  have h_step_51250 : IsOpen W := e.open_source.inter
    ((h_step_21938.continuousOn_fderiv_of_isOpen h_step_44149 le_rfl).isOpen_inter_preimage h_step_44149
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with h_step_35600
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm h_step_51250).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((h_step_15967 _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, h_step_51250,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', h_step_43071⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact h_step_15967 _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy h_step_16711
    have h_step_38403 : e y = (0, ζ y) := by rw [he, h_step_12080, h_step_16711]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← h_step_38403, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← h_step_38403, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, h_step_12080] at h1
    obtain ⟨h_step_40395, h_step_37471⟩ := Prod.mk.inj h1
    refine ⟨hw.2, h_step_40395, h_step_37471, ?_⟩
    intro u v h_step_33782 h_step_37412
    obtain ⟨E, h_step_26505, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h_step_54047 : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [h_step_54047, h_step_26505, h_step_16912 _ hw.2.2.1, ContinuousLinearMap.prod_apply, h_step_33782, h_step_37412]

end aux_sym_5167.AuxNs4944
