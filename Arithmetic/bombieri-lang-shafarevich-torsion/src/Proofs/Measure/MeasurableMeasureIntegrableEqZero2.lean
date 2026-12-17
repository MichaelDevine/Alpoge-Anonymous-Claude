import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegral36
import Proofs.Submodule.SubmoduleComplexInnerProdLe
import Proofs.Measure.MeasurableMeasureIntegrable10

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}


private lemma complex_eq_zero_lem_10 (y v : AuxStruct22 n) : aux_sym_1609 (fun _ : AuxStruct22 n => (0 : ℂ)) y v = 0 := by
  simp [aux_sym_1609]

private lemma eq_of_complex_deriv_lem_32 {θ θ' : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : AuxStruct22 n) :
    aux_sym_1609 (fun z => θ z + θ' z) y v = aux_sym_1609 θ y v + aux_sym_1609 θ' y v := by
  have := fderiv_add h h'
  simp only [aux_sym_1609, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma eq_of_complex_deriv_lem_29 (c : ℂ) {θ : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : DifferentiableAt ℝ θ y)
    (v : AuxStruct22 n) : aux_sym_1609 (fun z => c * θ z) y v = c * aux_sym_1609 θ y v := by
  simp only [aux_sym_1609, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma continuous_of_complex_lem_48 {θ : AuxStruct22 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : AuxStruct22 n) :
    Continuous fun y => aux_sym_1609 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma eq_zero_of_complex_lem_20 {θ : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ tsupport θ) (v : AuxStruct22 n) :
    aux_sym_1609 θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [aux_sym_1609, this]

private lemma measure_of_complex_continuous_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u w : AuxStruct22 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have h_step_35791 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y h_step_35791).continuousAt (h_step_54887.mem_nhds h_step_35791)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def expDef_2 (φ ψ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma aux_lt_lem_448 (φ ψ : AuxStruct22 n → ℝ) (y : AuxStruct22 n) : 0 < expDef_2 φ ψ y := Real.exp_pos _

private lemma continuous_lem_119 {Ω : Set (AuxStruct22 n)} {φ ψ : AuxStruct22 n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (expDef_2 φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def complexSumDef_5 (φ ψ : AuxStruct22 n → ℝ) (θ : Fin n → AuxStruct22 n → ℂ) (y : AuxStruct22 n) : ℂ :=
  (expDef_2 φ ψ y : ℂ) * conj (∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j))

private lemma sum_eq_zero_of_complex_i_union_lem {θ : Fin n → AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j) = 0 :=
  Finset.sum_eq_zero fun j _ => eq_zero_of_complex_lem_20 (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma measure_of_complex_continuous_lem_2 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {φ ψ : AuxStruct22 n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → AuxStruct22 n → ℂ} (hθ : ∀ j, auxDef_8083 Ω (θ j)) :
    MemLp (complexSumDef_5 φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have h_step_5514 : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => continuous_of_complex_lem_48 (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [sum_eq_zero_of_complex_i_union_lem h])) hKc
  exact measure_of_complex_continuous_lem h_step_54887 (continuous_ofReal.comp_continuousOn
    (continuous_lem_119 hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans h_step_5514)

private lemma complex_lem_347 {Ω : Set (AuxStruct22 n)} : auxDef_8083 Ω (0 : AuxStruct22 n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma of_complex_lem_234 {Ω : Set (AuxStruct22 n)} {θ θ' : AuxStruct22 n → ℂ} (h : auxDef_8083 Ω θ) (h' : auxDef_8083 Ω θ') :
    auxDef_8083 Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma of_complex_lem_107 {Ω : Set (AuxStruct22 n)} (c : ℂ) {θ : AuxStruct22 n → ℂ} (h : auxDef_8083 Ω θ) :
    auxDef_8083 Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma eq_of_complex_lem_461 (φ ψ : AuxStruct22 n → ℝ) {θ θ' : Fin n → AuxStruct22 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : AuxStruct22 n) :
    complexSumDef_5 φ ψ (fun j z => θ j z + θ' j z) y = complexSumDef_5 φ ψ θ y + complexSumDef_5 φ ψ θ' y := by
  simp only [complexSumDef_5, eq_of_complex_deriv_lem_32 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma eq_of_complex_lem_767 (φ ψ : AuxStruct22 n → ℝ) (c : ℂ) {θ : Fin n → AuxStruct22 n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : AuxStruct22 n) :
    complexSumDef_5 φ ψ (fun j z => conj c * θ j z) y = c * complexSumDef_5 φ ψ θ y := by
  simp only [complexSumDef_5, eq_of_complex_deriv_lem_29 _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma continuous_lem_195 {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u w : AuxStruct22 n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have h_step_35791 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y h_step_35791).continuousAt (h_step_54887.mem_nhds h_step_35791)).mul hw.continuousAt

private lemma integral_norm_eq_of_measure_lem {Ω : Set (AuxStruct22 n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma subset_of_complex_lem_5 {θ : AuxStruct22 n → ℂ} (v : AuxStruct22 n) :
    tsupport (fun y => aux_sym_1609 θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (eq_zero_of_complex_lem_20 h v)) (isClosed_tsupport _)

private lemma integrable_of_complex_lem {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω) {u θ : AuxStruct22 n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : auxDef_8083 Ω θ) (v : AuxStruct22 n) : Integrable fun y => u y * aux_sym_1609 θ y v :=
  (continuous_lem_195 h_step_54887 hu (continuous_of_complex_lem_48 hθ.1 v) ((subset_of_complex_lem_5 v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => aux_sym_1609 θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (subset_of_complex_lem_5 v)).mul_left

theorem aux_lem_2118 : auxDef_5320 := by
  intro _ hW h_step_17008 n Ω g F φ₀ φ ψ h_step_54887 hD hφ hψ h_step_2902 hη hg hf
  obtain ⟨η, b, h_step_24286, h_step_22696, h_step_13322⟩ := hη
  by_cases hM : aux_sym_127 Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : aux_sym_127 Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have h_step_34121 : MeasurableSet Ω := h_step_54887.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have h_step_20513 : ContinuousOn ψ Ω := hψ.continuousOn
  have aux_sym_8786 : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (expDef_2 φ ψ) Ω := continuous_lem_119 hφc h_step_20513
  have h_step_39268 : ∀ y, ((expDef_2 φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [expDef_2, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h_step_46863 : ContinuousOn (fun y => (expDef_2 φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (aux_lt_lem_448 φ ψ y).ne'
  have h_step_27715 : ∀ y, ‖(expDef_2 φ ψ y : ℂ)⁻¹‖ = (expDef_2 φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aux_lt_lem_448 φ ψ y)]
  have h_step_40784 : MemLp (fun y => g y * (expDef_2 φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (expDef_2 φ ψ y : ℂ)⁻¹) Ω := aux_sym_8786.mul h_step_46863
    have hmeas : AEStronglyMeasurable (fun y => g y * (expDef_2 φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable h_step_34121
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (expDef_2 φ ψ y : ℂ)⁻¹‖ ^ 2) =
        aux_sym_127 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold aux_sym_127
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, h_step_27715, h_step_39268]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := h_step_40784.toLp _ with hG
  have h_step_37899 : ∀ θ : Fin n → AuxStruct22 n → ℂ, (∀ j, auxDef_8083 Ω (θ j)) → MemLp (complexSumDef_5 φ ψ θ) 2 μ :=
    fun θ hθ => measure_of_complex_continuous_lem_2 h_step_54887 hφc h_step_20513 hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → AuxStruct22 n → ℂ, ∃ hθ : ∀ j, auxDef_8083 Ω (θ j), x = (h_step_37899 θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', h_step_23956, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => of_complex_lem_234 (hθ j) (h_step_23956 j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (eq_of_complex_lem_461 φ ψ (fun j => (hθ j).1) (fun j => (h_step_23956 j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => complex_lem_347, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [complexSumDef_5, show (0 : AuxStruct22 n → ℂ) = fun _ => 0 from rfl, complex_eq_zero_lem_10])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => of_complex_lem_107 _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (eq_of_complex_lem_767 φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have h_step_2030 : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(h_step_37899 θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, aux_sym_1609 g y (aux_decl_1015 j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((h_step_37899 θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * aux_sym_1609 (θ j) y (aux_decl_1015 j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (h_step_37899 θ hθ), MemLp.coeFn_toLp h_step_40784] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', complexSumDef_5, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (expDef_2 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (aux_lt_lem_448 φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * aux_sym_1609 (θ j) y (aux_decl_1015 j) :=
            integral_finsetSum _ fun j _ => (integrable_of_complex_lem h_step_54887 aux_sym_8786 (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * aux_sym_1609 (θ j) y (aux_decl_1015 j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [eq_zero_of_complex_lem_20 (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, aux_sym_1609 g y (aux_decl_1015 j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              MeasureIntegrableNs2.integral_eq_of_complex_lem_9 h_step_54887 hgd (hθ j) _
    have hnorm : ‖((h_step_37899 θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, aux_sym_1609 (θ j) y (aux_decl_1015 j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← integral_norm_eq_of_measure_lem]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (h_step_37899 θ hθ)] with y h1
      rw [h1, complexSumDef_5, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (aux_lt_lem_448 φ ψ y),
        Complex.norm_conj, mul_pow, expDef_2, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact MeasurableMeasureNs43.integral_norm_le_of_complex_lem_4 hW h_step_54887 hD hφ hψ h_step_2902 η b h_step_24286 h_step_22696 h_step_13322 hf hM' θ hθ
  set hL := Vᗮ.starProjection G with h_step_946
  have h_step_18642 : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal :=
    SubmoduleComplexNs.norm_le_of_submodule_complex_lem V G _ (by positivity) h_step_2030
  have h_step_27722 : ∀ θ, auxDef_8083 Ω θ → ∀ j, ∫ y in Ω, (expDef_2 φ ψ y : ℂ) * hL y * aux_sym_1609 θ y (aux_decl_1015 j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, auxDef_8083 Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact complex_lem_347
    have hsum : ∀ y, ∑ i, aux_sym_1609 (if i = j then θ else 0) y (aux_decl_1015 i) = aux_sym_1609 θ y (aux_decl_1015 j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : AuxStruct22 n → ℂ) = fun _ => 0 from rfl, complex_eq_zero_lem_10]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 h_step_18642 _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (h_step_37899 _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', complexSumDef_5, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (expDef_2 φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) h_step_54887.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := h_step_17008 n Ω _ h_step_54887 hloc h_step_27722
  refine ⟨h, hdiff, ?_⟩
  have hfin : aux_sym_127 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← integral_norm_eq_of_measure_lem, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold aux_sym_127
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp h_step_40784] with y h1 h2 h3
    have hc : (expDef_2 φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (aux_lt_lem_448 φ ψ y).ne'
    have h_step_53271 : hL y = h y * (expDef_2 φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have h_step_54981 : G y = g y * (expDef_2 φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [h_step_54981, h_step_53271, ← sub_mul, norm_mul, mul_pow, h_step_27715, h_step_39268]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (aux_sym_127 Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * aux_sym_127 Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end aux_sym_5167.AuxNs5459
