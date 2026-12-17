import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5717

open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547 aux_sym_310 aux_sym_1609 aux_decl_1015)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem eq_zero_of_complex_deriv_lem_7 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    aux_sym_1609 f z v = 0 := by
  unfold AuxNs5459.aux_sym_1609
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem eq_zero_of_complex_lem_147 {m : ℕ} (c : ℂ) (y v : AuxStruct22 m) : aux_sym_1609 (fun _ => c) y v = 0 := by
  simp [AuxNs5459.aux_sym_1609]

theorem eq_zero_of_complex_norm_lem_2 {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    aux_sym_1609 h z 1 = 0 := by
  have h_step_18726 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have aux_sym_398 : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv h_step_18726).neg
  have := eq_zero_of_complex_deriv_lem_7 hd 1
  unfold AuxNs5459.aux_sym_1609 at this ⊢
  rwa [aux_sym_398.fderiv_eq]

theorem eq_zero_of_complex_deriv_lem_13 (hF : ComplexDerivNormStruct) {m : ℕ} {f : AuxStruct22 m → ℂ} {y : AuxStruct22 m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : aux_sym_1609 f y (aux_decl_1015 j) = 0 := by
  have := (hF.aux_sym_5811 m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem sum_eq_of_complex_lem_14 {m : ℕ} (F : AuxStruct22 m →L[ℂ] ℂ) (w : AuxStruct22 m) :
    F w = ∑ j, w j * F (aux_decl_1015 j) := by
  conv_lhs => rw [show w = ∑ j, w j • aux_decl_1015 j by
    ext i
    simp [AuxNs5459.aux_decl_1015, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem aux_decl_21 : auxDef_9804 := by
  intro K h_step_29571 h_step_5210 hLog
  obtain ⟨c0, hc0⟩ := h_step_5210
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, h_step_46627⟩ := hc0 ε hε
  have hF : ComplexDerivNormStruct := K.first
  have h_step_22731 : ∀ z, AnalyticAt ℂ (aux_sym_3447 a) z := fun z => ((h_step_29571 n a).1 z).1
  have h_step_54600 : ∀ z, DifferentiableAt ℂ (aux_sym_3447 a) z := fun z => (h_step_22731 z).differentiableAt
  have h_step_35672 : ∀ z, DifferentiableAt ℝ (aux_sym_3447 a) z := fun z => (h_step_54600 z).restrictScalars ℝ
  have hlc : Continuous (aux_sym_3447 a) := continuous_iff_continuousAt.2 fun z => (h_step_54600 z).continuousAt
  have h_step_25284 : ∀ z, ContDiffAt ℝ ∞ (aux_sym_3447 a) z := fun z => ((h_step_22731 z).contDiffAt).restrict_scalars ℝ
  have h_step_20393 : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have h_step_52281 : ∀ z, ContDiffAt ℝ ∞ (fun z => h (aux_sym_3447 a z)) z := fun z => hh.contDiffAt.comp z (h_step_25284 z)
  have h_step_21151 : ∀ z, DifferentiableAt ℝ (fun z => h (aux_sym_3447 a z)) z := fun z => (h_step_20393 _).comp z (h_step_35672 z)
  have aux_sym_6653 : ∀ z : ℂ, ε / 2 < ‖z‖ → aux_sym_1609 h z 1 = 0 :=
    fun z hz => eq_zero_of_complex_norm_lem_2 hε (fun w hw => (h_step_46627 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), aux_sym_1609 (fun z => h (aux_sym_3447 a z)) y (aux_decl_1015 j) =
      aux_sym_1609 h (aux_sym_3447 a y) 1 * conj (fderiv ℂ (aux_sym_3447 a) y (aux_decl_1015 j)) :=
    fun y j => hF.chain (n + 1) h (aux_sym_3447 a) y (aux_decl_1015 j) (h_step_20393 _) (h_step_54600 y)
  have h_step_44704 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have h_step_39906 := K.germ (n + 1) Y _ (h_step_44704.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.aux_sym_94, ‖aux_sym_3447 a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (h_step_39906.aux_sym_5811 g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖aux_sym_3447 a z‖ < ε} from ⟨hx, hlt⟩)
  have h_step_26491 : ∀ y, ε ≤ ‖aux_sym_3447 a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖aux_sym_3447 a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + aux_sym_3447 a (C.p x) * h (aux_sym_3447 a (C.p x))) * g x,
    fun x j => g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 * conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := h_step_44704.eventually_nhds_fld x hx
    by_cases hlt : ‖aux_sym_3447 a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (aux_sym_3447 a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ h_step_50307 hξ
      refine ⟨(h_step_50307.contDiffAt.restrict_scalars ℝ).mul (h_step_52281 ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        h_step_50307.differentiableAt.restrictScalars ℝ
      show aux_sym_1609 _ ξ (aux_decl_1015 j) = g (C.sec x ξ) * aux_sym_1609 h (aux_sym_3447 a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (aux_sym_3447 a) (C.p (C.sec x ξ)) (aux_decl_1015 j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (aux_sym_3447 a z)) ξ (aux_decl_1015 j) hA
        (h_step_21151 ξ)).2.2.2.2.2, hchain, eq_zero_of_complex_deriv_lem_13 hF h_step_50307.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [h_step_26491 _ (not_lt.1 hlt), hsn] with ξ hξ h_step_55180
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show aux_sym_1609 _ ξ (aux_decl_1015 j) = g (C.sec x ξ) * aux_sym_1609 h (aux_sym_3447 a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (aux_sym_3447 a) (C.p (C.sec x ξ)) (aux_decl_1015 j))
      rw [eq_zero_of_complex_lem_147, h_step_55180.2.1, aux_sym_6653 _ hξ]
      simp
  · intro u hu x hx
    have hsn := h_step_44704.eventually_nhds_fld x hx
    have aux_sym_6294 : C.sec x (C.p x) = x := h_step_44704.fld_2276 x hx
    have h_step_53664 : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have h_step_26577 : ∀ j, aux_sym_1609 (fun z => u (C.sec x z)) (C.p x) (aux_decl_1015 j) =
        g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 * conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, aux_sym_1609 (fun z => aux_sym_3447 a z * u (C.sec x z)) (C.p x) (aux_decl_1015 j) =
        aux_sym_3447 a (C.p x) * (g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 *
          conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j))) := by
      intro j
      rw [(hF.ring (n + 1) (aux_sym_3447 a) (fun z => u (C.sec x z)) (C.p x) (aux_decl_1015 j) (h_step_35672 _)
        h_step_53664).2.2.2.2.2, h_step_26577, eq_zero_of_complex_deriv_lem_13 hF (h_step_54600 _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + aux_sym_3447 a (C.p (C.sec x z)) * h (aux_sym_3447 a (C.p (C.sec x z)))) *
      g (C.sec x z) - aux_sym_3447 a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖aux_sym_3447 a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have h_step_10155 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + aux_sym_3447 a z * h (aux_sym_3447 a z)) (C.p x) :=
        ((h_step_35672 _).mul (h_step_21151 _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + aux_sym_3447 a z * h (aux_sym_3447 a z)) * g (C.sec x z) -
          aux_sym_3447 a z * u (C.sec x z)) (C.p x) := (h1.mul h_step_10155).sub ((h_step_35672 _).mul h_step_53664)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.aux_sym_5811 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show aux_sym_1609 _ (C.p x) (aux_decl_1015 j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + aux_sym_3447 a z * h (aux_sym_3447 a z)) * g (C.sec x z))
            (fun z => aux_sym_3447 a z * u (C.sec x z)) (C.p x) (aux_decl_1015 j) (h1.mul h_step_10155)
            ((h_step_35672 _).mul h_step_53664)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + aux_sym_3447 a z * h (aux_sym_3447 a z)) (fun z => g (C.sec x z)) (C.p x)
            (aux_decl_1015 j) h1 h_step_10155).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => aux_sym_3447 a z * h (aux_sym_3447 a z)) (C.p x) (aux_decl_1015 j)
            (differentiableAt_const _) ((h_step_35672 _).mul (h_step_21151 _))).2.1,
          (hF.ring (n + 1) (aux_sym_3447 a) (fun z => h (aux_sym_3447 a z)) (C.p x) (aux_decl_1015 j) (h_step_35672 _)
            (h_step_21151 _)).2.2.2.2.2,
          eq_zero_of_complex_lem_147, eq_zero_of_complex_deriv_lem_13 hF hA.differentiableAt, eq_zero_of_complex_deriv_lem_13 hF (h_step_54600 _), hchain, aux_sym_6294]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - aux_sym_3447 a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((h_step_35672 _).mul h_step_53664)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.aux_sym_5811 (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show aux_sym_1609 _ (C.p x) (aux_decl_1015 j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => aux_sym_3447 a z * u (C.sec x z)) (C.p x) (aux_decl_1015 j)
          (differentiableAt_const _) ((h_step_35672 _).mul h_step_53664)).2.2.2.1, hlu, eq_zero_of_complex_lem_147,
          aux_sym_6653 _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, h_step_26491 _ (not_lt.1 hlt)] with ξ hξ h_step_31287
        rw [hξ.2.1, (h_step_46627 _).2.2 h_step_31287.le]
        ring
  · intro x hx
    have h_step_55136 := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (aux_sym_3447 a) (h_step_22731 _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + aux_sym_3447 a (C.p x) * h (aux_sym_3447 a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h_step_46627 _).1
    · intro h0
      show (1 + aux_sym_3447 a (C.p x) * h (aux_sym_3447 a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (h_step_46627 _).2.2 (by linarith : ε / 2 ≤ ‖aux_sym_3447 a (C.p x)‖)
      refine ⟨show (1 + aux_sym_3447 a (C.p x) * h (aux_sym_3447 a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 * conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j)) = 0
      rw [aux_sym_6653 _ (by linarith)]
      simp
    · intro w
      show ‖aux_sym_352 (fun j => g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 *
        conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j))) w‖ ^ 2 ≤ _
      have h_step_16059 : aux_sym_352 (fun j => g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 *
          conj (fderiv ℂ (aux_sym_3447 a) (C.p x) (aux_decl_1015 j))) w =
          g x * aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1 * conj (fderiv ℂ (aux_sym_3447 a) (C.p x) w) := by
        rw [sum_eq_of_complex_lem_14 (fderiv ℂ (aux_sym_3447 a) (C.p x)) w]
        simp only [aux_sym_352, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h_step_16059, h_step_55136.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖aux_sym_3447 a (C.p x)‖ < ε
      · have hd := (h_step_46627 (aux_sym_3447 a (C.p x))).2.1
        have h_step_14704 : 0 ≤ ‖aux_sym_3447 a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖aux_sym_3447 a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ h_step_14704 hlt.le 2
        have aux_sym_5010 : (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have h_step_12493 : ‖aux_sym_1609 h (aux_sym_3447 a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left aux_sym_5010 (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (aux_sym_3447 a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖aux_sym_3447 a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (aux_sym_3447 a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact h_step_12493.trans hc
      · rw [aux_sym_6653 _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end AuxNs5717

theorem AuxNs5717 : auxDef_9804 := by
  exact aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs5717.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
