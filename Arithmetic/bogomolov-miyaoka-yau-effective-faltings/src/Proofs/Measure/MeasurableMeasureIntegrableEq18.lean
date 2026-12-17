import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5656

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open AuxNs5459 (AuxStruct22 aux_sym_310 aux_sym_1609 aux_decl_1015)

variable {n : ℕ}

theorem aux_eq_lem_74 (v a a' : AuxStruct22 n) : aux_sym_352 v (a + a') = aux_sym_352 v a + aux_sym_352 v a' := by
  simp [aux_sym_352, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_14094 (v a : AuxStruct22 n) (c : ℂ) : aux_sym_352 v (c • a) = conj c * aux_sym_352 v a := by
  simp only [aux_sym_352, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem aux_eq_zero_lem_1339 (v : AuxStruct22 n) : aux_sym_352 v 0 = 0 := by simp [aux_sym_352]

theorem eq_of_complex_lem_458 (v : AuxStruct22 n) (c : ℂ) (j : Fin n) : aux_sym_352 v (c • aux_decl_1015 j) = v j * conj c := by
  rw [aux_eq_lem_14094]
  simp [aux_sym_352, aux_decl_1015, Pi.single_apply, mul_comm]

theorem eq_of_nhds_lem_11 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (h : f =ᶠ[𝓝 y] g) (z : AuxStruct22 n) :
    aux_sym_310 f y z = aux_sym_310 g y z := by
  simp only [AuxNs5459.aux_sym_310, h.fderiv_eq]

theorem aux_eq_zero_lem_294 (f : AuxStruct22 n → AuxStruct22 n) (y : AuxStruct22 n) (h : f =ᶠ[𝓝 y] 0) :
    complexSumDef_55 f y = 0 := by
  unfold complexSumDef_55
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [eq_of_nhds_lem_11 hk]
  simp [AuxNs5459.aux_sym_310]

theorem eq_of_complex_nhds_lem_2 (F : ComplexDerivNormStruct) (f : AuxStruct22 n → AuxStruct22 n) (θ : AuxStruct22 n → ℂ) (j : Fin n)
    (y : AuxStruct22 n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • aux_decl_1015 j) :
    complexSumDef_55 f y = conj (aux_sym_1609 θ y (aux_decl_1015 j)) := by
  unfold complexSumDef_55
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, aux_decl_1015]
    rw [eq_of_nhds_lem_11 hj]
    exact (F.star n θ y (aux_decl_1015 j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, aux_decl_1015, hk]
    rw [eq_of_nhds_lem_11 hk']
    simp [AuxNs5459.aux_sym_310]
  · simp

end AuxNs5656

namespace AuxNs5656

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open AuxNs5459 (AuxStruct22 aux_sym_310 aux_sym_1609 aux_decl_1015)

theorem aux_decl_21 : auxDef_7663 := by
  intro aux_sym_3549 aux_sym_5388 n Y _ _ C w v M hC hw h_step_22472 aux_sym_6589 hM hest
  have G : C.aux_decl_610 := aux_sym_3549.germ n Y C hC
  have aux_sym_7035 : C.MeasurableMeasureIntegralStruct := aux_sym_3549.mass n Y C hC
  have AuxStruct153 : C.AuxNs5246 := aux_sym_3549.form n Y C hC
  have aux_sym_5369 : ComplexDerivNormStruct := aux_sym_3549.first
  have := hC.borel
  have hvc : ContinuousOn v C.aux_sym_94 := (G.smooth (AuxStruct22 n) v aux_sym_6589).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.aux_sym_94 :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → AuxStruct22 n) :=
    { carrier := {a | C.auxDef_101 a ∧ ∃ K, C.compactDef K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(AuxStruct153.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : AuxStruct22 n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(AuxStruct153.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have h_step_5151 : ∀ a : S, C.auxDef_101 (a : Y → AuxStruct22 n) ∧ ∃ K, C.compactDef K (a : Y → AuxStruct22 n) :=
    fun a => a.2
  have h_step_16059 : ∀ a : S, Integrable (fun x => aux_sym_352 (v x) ((a : Y → AuxStruct22 n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_step_5151 a
    have hac : ContinuousOn (a : Y → AuxStruct22 n) C.aux_sym_94 := (G.smooth (AuxStruct22 n) _ ha).1
    have hc : ContinuousOn (fun x => aux_sym_352 (v x) ((a : Y → AuxStruct22 n) x)) C.aux_sym_94 := by
      unfold aux_sym_352
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have h_step_6688 : C.compactDef K (fun x => aux_sym_352 (v x) ((a : Y → AuxStruct22 n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, aux_eq_zero_lem_1339]⟩
    exact memLp_one_iff_integrable.1 ((aux_sym_7035.cont ℂ _ hc).2.1 K 1 h_step_6688)
  let D : S → Y → ℂ := fun a x => C.aux_sym_3308 (a : Y → AuxStruct22 n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_step_5151 a
    obtain ⟨hs, -, h_step_55273⟩ := AuxStruct153.aux_sym_3308 _ ha
    have hc : ContinuousOn (D a) C.aux_sym_94 := (G.smooth ℂ _ hs).1.mul hsq
    have h_step_6688 : C.compactDef K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (h_step_55273 K hK).2.2 x hx hxK]⟩
    exact (aux_sym_7035.cont ℂ _ hc).2.1 K 2 h_step_6688
  have aux_sym_1264 : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [aux_sym_7035.fld_2129] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((AuxStruct153.linear _ _ 1 (h_step_5151 a).1 (h_step_5151 a').1).2.2 x hx).1]
    ring
  have aux_sym_2955 : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [aux_sym_7035.fld_2129] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((AuxStruct153.linear _ _ c (h_step_5151 a).1 (h_step_5151 a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, aux_sym_352 (v x) ((a : Y → AuxStruct22 n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, aux_eq_lem_74]
        rw [integral_add (h_step_16059 a) (h_step_16059 a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, aux_eq_lem_14094, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := h_step_5151 a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.aux_sym_3308 (a : Y → AuxStruct22 n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [aux_sym_7035.fld_2129] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (h_step_22472 x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, h_step_269, h_step_13490, hΛ⟩ := aux_sym_5388 Y S C.μ D Λ M hM hD aux_sym_1264 aux_sym_2955 hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable h_step_269.aestronglyMeasurable).mul
      (aux_sym_7035.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := h_step_269.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [aux_sym_7035.fld_2129] with x hx
          have hx0 := h_step_22472 x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h_step_13490
  intro O σ hσ
  have h_step_10452 : MeasurableSet O := hσ.1.measurableSet
  have h_step_5657 : IsOpen (σ '' O) := (G.aux_sym_8886 O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, h_step_46878⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have h_step_48952 : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_step_46878
    have h_step_38542 : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (h_step_46878.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have h_step_31218 : C.auxDef_2664 (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, h_step_48952.trans hσ.2.1, hσ.2.2.1.mono h_step_48952, fun z hz => hσ.2.2.2 z (h_step_48952 hz)⟩
    obtain ⟨b, hb⟩ := ((aux_sym_7035.cont ℂ _ hsq).2.2 _ isOpen_ball hBc h_step_38542).1
    have aux_sym_6094 : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (h_step_269.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem aux_sym_6094] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (h_step_48952 hz)]
      exact hz
    have hu' := ((aux_sym_7035.aux_sym_8886 ℂ _ σ _ h_step_31218).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, h_step_5732, h_step_41524⟩ := hθ
    let θ' : AuxStruct22 n → AuxStruct22 n := fun z => conj (θ z) • aux_decl_1015 j
    have h_step_42366 : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨h_step_14623, h_step_55468, h_step_48935⟩ :=
      G.lift (AuxStruct22 n) O σ θ' hσ h_step_42366 (h_step_5732.mono hsupp) ((closure_mono hsupp).trans h_step_41524)
    have hmem : C.lift O σ θ' ∈ S := ⟨h_step_14623, tsupport θ', h_step_55468⟩
    have hpa : ∀ x, aux_sym_352 (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [AuxNs2555.lift, hx, θ', eq_of_complex_lem_458]
      · simp [AuxNs2555.lift, hx, aux_eq_zero_lem_1339]
    have hL : ∫ x, aux_sym_352 (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator h_step_5657.measurableSet,
        (aux_sym_7035.aux_sym_8886 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_step_10452 fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (aux_sym_1609 θ ξ (aux_decl_1015 j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (aux_sym_1609 θ (C.p x) (aux_decl_1015 j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [aux_sym_7035.fld_2129] with x hx
        by_cases h_step_30374 : x ∈ σ '' O
        · rw [indicator_of_mem h_step_30374]
          simp only [D, AuxNs2555.aux_sym_3308]
          rw [eq_of_complex_nhds_lem_2 aux_sym_5369 _ θ j _ ((h_step_48935 x hx).1 h_step_30374)]
        · rw [indicator_of_notMem h_step_30374]
          simp only [D, AuxNs2555.aux_sym_3308]
          rw [aux_eq_zero_lem_294 _ _ ((h_step_48935 x hx).2 h_step_30374)]
          ring
      rw [integral_congr_ae hae, integral_indicator h_step_5657.measurableSet, (aux_sym_7035.aux_sym_8886 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_step_10452 fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have h_step_19756 := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at h_step_19756
    rw [hL, hR] at h_step_19756
    have hc := congrArg conj h_step_19756
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end AuxNs5656

theorem AuxNs5656 : auxDef_7663 := by
  exact AuxNs5656.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
