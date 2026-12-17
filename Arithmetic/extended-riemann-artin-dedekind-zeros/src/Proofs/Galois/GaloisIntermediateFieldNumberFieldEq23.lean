module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq21
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisNumberFieldIdealEq10
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField

private theorem intermediate_field_eq_of_galois_number_field_lem {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ∃ F : IntermediateField ℚ M, algHomSubgroupDef_2 F M = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  ext σ
  change (∀ x : IntermediateField.fixedField H,
      σ (algebraMap (IntermediateField.fixedField H) M x) =
        algebraMap (IntermediateField.fixedField H) M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField H : IntermediateField ℚ M) : Set M)
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h ⟨y, hy⟩
  · intro h x
    exact h x x.2

private theorem eq_zero_of_number_field_complex_lem {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K) {ξ f : ℂ → ℂ}
    (h_step_6483 : Differentiable ℂ ξ)
    (h_step_23702 : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.aux_sym_146 s * c.complexCoeffDef s)
    (h_step_28908 : ξ 1 = 0) (hfd : Differentiable ℂ f)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.complexCoeffDef s) :
    f 1 = 0 := by
  have h_step_4121 : Differentiable ℂ fun s => (c.aux_sym_146 s)⁻¹ := by
    have h : (fun s => (c.aux_sym_146 s)⁻¹) = fun s =>
        ((Complex.Gammaℝ s)⁻¹) ^ (NumberField.InfinitePlace.nrRealPlaces K - c.aux_sym_4017.card) *
          ((Complex.Gammaℝ (s + 1))⁻¹) ^ c.aux_sym_4017.card *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
      funext s
      simp only [aux_sym_851.aux_sym_146, mul_inv, inv_pow]
    rw [h]
    have h1 : Differentiable ℂ fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
    exact ((Complex.differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set g : ℂ → ℂ := fun s => ξ s * (s⁻¹ * (c.aux_sym_146 s)⁻¹) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    have h_step_18726 : z ≠ 0 := by
      rintro rfl
      simp [hU] at hz
    exact ((h_step_6483 z).mul ((differentiableAt_id.inv h_step_18726).mul (h_step_4121 z))).differentiableWithinAt
  have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hfg : Set.EqOn f g U := by
    refine (hfd.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]) ?_
    filter_upwards [hV] with s hs
    have hs' : 1 < s.re := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hΓ : c.aux_sym_146 s ≠ 0 := by
      simp only [aux_sym_851.aux_sym_146]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hfeq s hs']
    show (s - 1) * c.complexCoeffDef s = ξ s * (s⁻¹ * (c.aux_sym_146 s)⁻¹)
    rw [h_step_23702 s hs', show s * (s - 1) * c.aux_sym_146 s * c.complexCoeffDef s * (s⁻¹ * (c.aux_sym_146 s)⁻¹)
      = (s * s⁻¹) * (c.aux_sym_146 s * (c.aux_sym_146 s)⁻¹) * ((s - 1) * c.complexCoeffDef s) by ring,
      mul_inv_cancel₀ hs0, mul_inv_cancel₀ hΓ, one_mul, one_mul]
  rw [hfg (show (1 : ℂ) ∈ U by simp [hU])]
  simp only [hg, h_step_28908, zero_mul]

private theorem complex_deriv_le_lem_8 {f L : ℂ → ℂ} (hfd : Differentiable ℂ f) (hf1 : f 1 = 0)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) {C B : ℝ}
    (hfb : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 1 < s.re → F s = L s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  have h_step_55963 : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
  have aux_sym_1515 : ∀ s : ℂ, s ≠ 1 → dslope f 1 s = f s / (s - 1) := by
    intro s hs
    rw [dslope_of_ne f hs, slope_def_field, hf1, sub_zero]
  obtain ⟨M0, aux_sym_7333⟩ :=
    (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn h_step_55963.continuous.continuousOn
  refine ⟨dslope f 1, h_step_55963, fun s hs => ?_, max C 0 + max M0 0, max B 0, fun s hs => ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    rw [aux_sym_1515 s hs1, hfeq s hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
  · have hx1 : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hX : (1 : ℝ) ≤ (1 + ‖s‖) ^ max B 0 := Real.one_le_rpow hx1 (le_max_right B 0)
    have hXB : (1 + ‖s‖) ^ B ≤ (1 + ‖s‖) ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B 0)
    have hpos : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) B
    have aux_sym_9176 := le_max_right C 0
    have hM := le_max_right M0 0
    by_cases hd : ‖s - 1‖ ≤ 1
    · have hb := aux_sym_7333 s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      nlinarith [le_max_left M0 0, mul_nonneg hM (sub_nonneg.mpr hX),
        mul_nonneg aux_sym_9176 (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]
    · push_neg at hd
      have hs1 : s ≠ 1 := by
        rintro rfl
        norm_num at hd
      have hb : ‖dslope f 1 s‖ ≤ ‖f s‖ := by
        rw [aux_sym_1515 s hs1, norm_div]
        exact div_le_self (norm_nonneg _) hd.le
      have hf := hfb s hs
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hpos,
        mul_le_mul_of_nonneg_left hXB aux_sym_9176,
        mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem complex_deriv_le_of_subgroup_lem (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (H : Subgroup Gal(M/ℚ))
    (ψ : H →* ℂˣ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s)) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  classical
  obtain ⟨aux_sym_849, rfl⟩ := intermediate_field_eq_of_galois_number_field_lem H
  let e : Gal(M/aux_sym_849) →* algHomSubgroupDef_2 aux_sym_849 M :=
    { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  set ψ' : Gal(M/aux_sym_849) →* ℂˣ := ψ.comp e
  have he : ∀ h : algHomSubgroupDef_2 aux_sym_849 M, e (algHomDef_183 h) = h :=
    fun h => Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have hind : subgroupComplexDef_12 (algHomSubgroupDef_2 aux_sym_849 M) ψ = subgroup_complex_aux (algHomSubgroupDef_2 aux_sym_849 M) (complexDef_201 fun g => (ψ' g : ℂ)) := by
    funext g
    unfold subgroupComplexDef_12
    congr 1
  obtain ⟨c, hc, -⟩ := hR aux_sym_849 M ψ'
  have hrc : galoisIdealComplexDef ψ' c := hc
  have hL : ∀ s : ℂ, 1 < s.re →
      Complex.exp (complexSumDef_24 (subgroupComplexDef_12 (algHomSubgroupDef_2 aux_sym_849 M) ψ) s) = c.complexCoeffDef s := by
    intro s hs
    rw [hind, AuxNs135.eq_of_galois_complex_lem (fun g => (ψ' g : ℂ)) hs]
    exact AuxNs135.complex_exp_eq_of_galois_lem_2 ψ' c hrc hs
  obtain ⟨⟨ξ, h_step_6483, h_step_23702, h_step_12211⟩, f, hfd, hfeq, C, B, hfb⟩ := hH aux_sym_849 c
  by_cases hψ : ψ = 1
  · refine ⟨f, hfd, fun s hs => ?_, C, B, hfb⟩
    rw [hfeq s hs, hL s hs, complexDef_449, if_pos hψ, pow_one]
  · have hnp : ¬ c.aux_sym_72 := by
      intro hP
      apply hψ
      have h1 := eq_of_galois_number_field_lem_2 ψ' c hrc hP
      refine MonoidHom.ext fun h => ?_
      have h2 : ψ' (algHomDef_183 h) = 1 := by rw [h1]; rfl
      rw [MonoidHom.one_apply, ← he h]
      exact h2
    have hf1 := eq_zero_of_number_field_complex_lem c h_step_6483 h_step_23702 (h_step_12211 hnp).1 hfd hfeq
    obtain ⟨F, h_step_55963, h_step_47360, C', B', h_step_9688⟩ := complex_deriv_le_lem_8 hfd hf1 hfeq hfb
    refine ⟨F, h_step_55963, fun s hs => ?_, C', B', h_step_9688⟩
    rw [h_step_47360 s hs, hL s hs, complexDef_449, if_neg hψ, pow_zero, one_mul]

end aux_sym_10207.AuxNs6470
