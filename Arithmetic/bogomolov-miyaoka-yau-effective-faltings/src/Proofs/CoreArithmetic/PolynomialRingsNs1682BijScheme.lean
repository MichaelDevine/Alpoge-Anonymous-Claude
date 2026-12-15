import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace CoreArithmeticNs2270

variable {N r n : ℕ}

theorem bij_prop_of_scheme_lem (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (core_arithmetic_eq_lem_15176 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) : Function.Bijective (A.prod B) := by
  choose v core_arithmetic_eq_lem_15176 using core_arithmetic_eq_lem_15176
  have hs : Function.Surjective (A.prod B) := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hA a
    refine ⟨x + ∑ i, (b i - B x i) • v i, ?_⟩
    have h1 : A (x + ∑ i, (b i - B x i) • v i) = a := by simp [map_sum, (core_arithmetic_eq_lem_15176 _).1, hx]
    have h2 : B (x + ∑ i, (b i - B x i) • v i) = b := by
      ext j
      simp [map_sum, (core_arithmetic_eq_lem_15176 _).2, Finset.sum_apply, Pi.single_apply]
    simp [h1, h2]
  refine ⟨?_, hs⟩
  have hr : Module.finrank ℂ (Fin N → ℂ) = Module.finrank ℂ ((Fin r → ℂ) × (Fin n → ℂ)) := by
    simp [Module.finrank_prod, hrn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr
    (f := ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _))).mpr hs

theorem absDef_28 (A : (Fin N → ℂ) →L[ℂ] (Fin r → ℂ)) (B : (Fin N → ℂ) →L[ℂ] (Fin n → ℂ))
    (hrn : r + n = N) (hA : Function.Surjective A)
    (core_arithmetic_eq_lem_15176 : ∀ i, ∃ v, A v = 0 ∧ B v = Pi.single i 1) :
    ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = A.prod B := by
  refine ⟨(LinearEquiv.ofBijective ((A.prod B : (Fin N → ℂ) →L[ℂ] _) : (Fin N → ℂ) →ₗ[ℂ] _)
    (bij_prop_of_scheme_lem A B hrn hA core_arithmetic_eq_lem_15176)).toContinuousLinearEquiv, ?_⟩
  ext x : 1
  rfl

end CoreArithmeticNs2270

theorem CoreArithmeticNs2270 : IsDerivSurjExistsPred := by
  intro N r n F ζ y₀ W₀ hrn h_step_hyp_49882 hy₀ hF hζ hsurj core_arithmetic_eq_lem_15176
  obtain ⟨Φ, h_step_hyp_9482⟩ : ∃ Φ : (Fin N → ℂ) → (Fin r → ℂ) × (Fin n → ℂ), Φ = fun y => (F y, ζ y) :=
    ⟨_, rfl⟩
  have h_step_hyp_13688 : ∀ y, Φ y = (F y, ζ y) := fun y => by rw [h_step_hyp_9482]
  have h_step_hyp_24786 : ContDiffOn ℂ 1 Φ W₀ := h_step_hyp_9482 ▸ hF.prodMk hζ
  have h_mem_hyp_1314 : ∀ y ∈ W₀, ContDiffAt ℂ 1 Φ y := fun y hy => h_step_hyp_24786.contDiffAt (h_step_hyp_49882.mem_nhds hy)
  have h_step_hyp_19122 : ∀ y ∈ W₀, fderiv ℂ Φ y = (fderiv ℂ F y).prod (fderiv ℂ ζ y) := fun y hy => by
    rw [h_step_hyp_9482]
    exact DifferentiableAt.fderiv_prodMk
      ((hF.contDiffAt (h_step_hyp_49882.mem_nhds hy)).differentiableAt one_ne_zero)
      ((hζ.contDiffAt (h_step_hyp_49882.mem_nhds hy)).differentiableAt one_ne_zero)
  obtain ⟨Φ', h_step_hyp_48670⟩ : ∃ Φ' : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (Φ' : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ y₀ := by
    rw [h_step_hyp_19122 y₀ hy₀]
    exact CoreArithmeticNs2270.absDef_28 _ _ hrn hsurj core_arithmetic_eq_lem_15176
  have h_step_hyp_7622 : HasFDerivAt Φ (Φ' : (Fin N → ℂ) →L[ℂ] _) y₀ := by
    rw [h_step_hyp_48670]
    exact ((h_mem_hyp_1314 y₀ hy₀).differentiableAt one_ne_zero).hasFDerivAt
  set e := (h_mem_hyp_1314 y₀ hy₀).toOpenPartialHomeomorph Φ h_step_hyp_7622 one_ne_zero with h_step_hyp_55846
  have he : (e : (Fin N → ℂ) → _) = Φ := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  set W := e.source ∩ (W₀ ∩ fderiv ℂ Φ ⁻¹'
    Set.range (ContinuousLinearEquiv.toContinuousLinearMap
      (M₁ := Fin N → ℂ) (M₂ := (Fin r → ℂ) × (Fin n → ℂ)) (σ₁₂ := RingHom.id ℂ))) with h_step_hyp_22118
  have h_eq_hyp_8942 : IsOpen W := e.open_source.inter
    ((h_step_hyp_24786.continuousOn_fderiv_of_isOpen h_step_hyp_49882 le_rfl).isOpen_inter_preimage h_step_hyp_49882
      ContinuousLinearEquiv.isOpen)
  set U := (fun w : Fin n → ℂ => ((0 : Fin r → ℂ), w)) ⁻¹' (e.target ∩ e.symm ⁻¹' W)
    with h_step_hyp_40330
  have hUo : IsOpen U :=
    (e.isOpen_inter_preimage_symm h_eq_hyp_8942).preimage (continuous_const.prodMk continuous_id)
  have hfd : ∀ w ∈ U, ∃ E : (Fin N → ℂ) ≃L[ℂ] ((Fin r → ℂ) × (Fin n → ℂ)),
      (E : (Fin N → ℂ) →L[ℂ] _) = fderiv ℂ Φ (e.symm (0, w)) ∧
      HasFDerivAt e (E : (Fin N → ℂ) →L[ℂ] _) (e.symm (0, w)) := by
    intro w hw
    obtain ⟨E, hE⟩ := hw.2.2.2
    refine ⟨E, hE, ?_⟩
    rw [he, hE]
    exact ((h_mem_hyp_1314 _ hw.2.2.1).differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨U, W, fun w => e.symm (0, w), hUo, h_eq_hyp_8942,
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, hy₀, Φ', h_step_hyp_48670⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨E, -, hE⟩ := hfd w hw
    have hc : ContDiffAt ℂ 1 e (e.symm (0, w)) := by rw [he]; exact h_mem_hyp_1314 _ hw.2.2.1
    exact ((e.contDiffAt_symm hw.1 hE hc).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro y hy h_lt_hyp_644
    have h_step_hyp_43492 : e y = (0, ζ y) := by rw [he, h_step_hyp_13688, h_lt_hyp_644]
    refine ⟨ζ y, ?_, ?_⟩
    · show (0, ζ y) ∈ e.target ∧ e.symm (0, ζ y) ∈ W
      rw [← h_step_hyp_43492, e.left_inv hy.1]
      exact ⟨e.map_source hy.1, hy⟩
    · show e.symm (0, ζ y) = y
      rw [← h_step_hyp_43492, e.left_inv hy.1]
  · intro w hw
    have h1 := e.right_inv hw.1
    rw [he, h_step_hyp_13688] at h1
    obtain ⟨h_mem_hyp_3122, h_step_hyp_42446⟩ := Prod.mk.inj h1
    refine ⟨hw.2, h_mem_hyp_3122, h_step_hyp_42446, ?_⟩
    intro u v h_step_hyp_38258 h_step_hyp_42392
    obtain ⟨E, h_step_hyp_30020, hE⟩ := hfd w hw
    have hψ : HasFDerivAt (fun w : Fin n → ℂ => e.symm (0, w))
        ((E.symm : ((Fin r → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin N → ℂ)).comp
          ((0 : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ)).prod (ContinuousLinearMap.id ℂ _))) w :=
      (e.hasFDerivAt_symm hw.1 hE).comp w ((hasFDerivAt_const 0 w).prodMk (hasFDerivAt_id w))
    rw [hψ.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h_step_hyp_61088 : E v = (E : (Fin N → ℂ) →L[ℂ] _) v := rfl
    rw [h_step_hyp_61088, h_step_hyp_30020, h_step_hyp_19122 _ hw.2.2.1, ContinuousLinearMap.prod_apply, h_step_hyp_38258, h_step_hyp_42392]

end Arithmetic2.PolynomialRingsNs1682
