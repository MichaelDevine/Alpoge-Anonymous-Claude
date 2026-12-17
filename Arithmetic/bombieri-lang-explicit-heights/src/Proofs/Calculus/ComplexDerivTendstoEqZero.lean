import Proofs.General.AuxLemmas407

noncomputable section

open Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.ComplexDerivNs10

theorem complex_deriv_eq_zero_lem_4 {n : ℕ} {f : AuxStruct22 n × ℂ → ℂ} {x : AuxStruct22 n} {t c : ℂ}
    (hf : ContDiffAt ℂ 1 f (x, t)) (hc : HasDerivAt (fun s => f (x, s)) c t) (hc0 : c ≠ 0)
    (h0 : f (x, t) = 0) :
    ∃ φ : AuxStruct22 n → ℂ, φ x = t ∧ DifferentiableAt ℂ φ x ∧ ∀ᶠ ξ in 𝓝 x, f (ξ, φ ξ) = 0 := by
  set D := fderiv ℂ f (x, t) with h_step_7547
  have hD : HasStrictFDerivAt f D (x, t) := hf.hasStrictFDerivAt one_ne_zero
  have h_step_3241 : D ((0 : AuxStruct22 n), (1 : ℂ)) = c := by
    have h1 : HasDerivAt (fun s : ℂ => ((x, s) : AuxStruct22 n × ℂ)) ((0 : AuxStruct22 n), (1 : ℂ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (hD.hasFDerivAt.comp_hasDerivAt t h1).unique hc
  have hsplit : ∀ (u : AuxStruct22 n) (s : ℂ), D (u, s) = D (u, 0) + s * c := by
    intro u s
    have : ((u, s) : AuxStruct22 n × ℂ) = (u, 0) + s • ((0 : AuxStruct22 n), (1 : ℂ)) := by ext <;> simp
    rw [this, map_add, map_smul, h_step_3241, smul_eq_mul]
  set Φ' : (AuxStruct22 n × ℂ) →L[ℂ] (AuxStruct22 n × ℂ) := (ContinuousLinearMap.fst ℂ (AuxStruct22 n) ℂ).prod D
    with h_step_43071
  set Ψ : (AuxStruct22 n × ℂ) →L[ℂ] (AuxStruct22 n × ℂ) := (ContinuousLinearMap.fst ℂ (AuxStruct22 n) ℂ).prod
      (c⁻¹ • (ContinuousLinearMap.snd ℂ (AuxStruct22 n) ℂ -
        (D.comp (ContinuousLinearMap.inl ℂ (AuxStruct22 n) ℂ)).comp (ContinuousLinearMap.fst ℂ (AuxStruct22 n) ℂ)))
    with hΨ
  have hleft : Function.LeftInverse Ψ Φ' := by
    rintro ⟨u, s⟩
    simp only [h_step_43071, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit u s]
    ext
    · rfl
    · simp only
      field_simp
      ring
  have hright : Function.RightInverse Ψ Φ' := by
    rintro ⟨u, r⟩
    simp only [h_step_43071, hΨ, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hsplit]
    ext
    · rfl
    · simp only
      field_simp
      ring
  set e := ContinuousLinearEquiv.equivOfInverse Φ' Ψ hleft hright
  have hΦ : HasStrictFDerivAt (fun p : AuxStruct22 n × ℂ => (p.1, f p))
      (e : (AuxStruct22 n × ℂ) →L[ℂ] (AuxStruct22 n × ℂ)) (x, t) :=
    hasStrictFDerivAt_fst.prodMk hD
  have himage : (((x, t) : AuxStruct22 n × ℂ).1, f (x, t)) = (x, 0) := by simp [h0]
  refine ⟨fun ξ => (hΦ.localInverse _ _ _ (ξ, 0)).2, ?_, ?_, ?_⟩
  · have h := hΦ.localInverse_apply_image
    rw [himage] at h
    simp only
    rw [h]
  · have hψ : DifferentiableAt ℂ (hΦ.localInverse _ _ _) (x, 0) := by
      have h := hΦ.to_localInverse.differentiableAt
      rwa [himage] at h
    have aux_sym_7472 : DifferentiableAt ℂ (fun ξ : AuxStruct22 n => ((ξ, 0) : AuxStruct22 n × ℂ)) x :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hψ.comp x aux_sym_7472).snd
  · have aux_sym_398 := hΦ.eventually_right_inverse
    rw [himage] at aux_sym_398
    have htend : Tendsto (fun ξ : AuxStruct22 n => ((ξ, 0) : AuxStruct22 n × ℂ)) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [htend.eventually aux_sym_398] with ξ hξ
    have h1 := congrArg Prod.fst hξ
    have h2 := congrArg Prod.snd hξ
    simp only at h1 h2
    have h_step_16059 : hΦ.localInverse _ _ _ (ξ, 0) = (ξ, (hΦ.localInverse _ _ _ (ξ, 0)).2) :=
      Prod.ext h1 rfl
    rw [← h_step_16059]
    exact h2

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs4119.ComplexDerivNs10
