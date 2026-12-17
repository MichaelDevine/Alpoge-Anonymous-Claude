import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs5626

open MeasureTheory Filter AuxNs5459

theorem aux_lem_72 : auxDef_3917 := by
  intro aux_sym_6199 aux_sym_6077 ap ws aux_sym_5923 n Y _ _ C φ F s v hC hpc hφ hs hs0 aux_sym_6589 hF h_step_33782
  have hG : C.aux_decl_610 := aux_sym_6199.germ n Y C hC
  have hM : C.MeasurableMeasureIntegralStruct := aux_sym_6199.mass n Y C hC
  have h_step_34467 : C.AuxNs5246 := aux_sym_6199.form n Y C hC
  have aux_sym_4289 : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_step_52148 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have h_step_30459 : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have h_step_28198 : ∀ x ∈ C.aux_sym_94, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.aux_sym_5807 φ x a
        - aux_sym_3547 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖complexDef_197 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖aux_sym_352 (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.aux_sym_5807 φ x a
        - aux_sym_3547 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖complexDef_197 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := h_step_33782 x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (aux_sym_6077 n s (C.p x) a (C.aux_sym_5807 φ x a) (aux_sym_4289 _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have h_step_15649 := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ h_step_52148 h_step_30459 hpos aux_sym_6589 hF h_step_28198
  have hφc : ContinuousOn φ C.aux_sym_94 := (hG.smooth ℝ φ hφ.1).1
  have h_step_10880 : ContinuousOn (fun x => s (C.p x)) C.aux_sym_94 :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.aux_sym_94 :=
    (((continuousOn_const.sub h_step_10880).sub h_step_10880.rexp).add
      (continuousOn_const.mul h_step_10880.neg.rexp)).mul hφc.rexp
  have h_step_22472 : ∀ x ∈ C.aux_sym_94, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have aux_sym_7333 : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.fld_2129] with x hx
    exact mul_nonneg (h_step_33782 x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, h_step_31858⟩ := ws n Y C _ v _ hC hwc h_step_22472 (h_step_34467.exact v aux_sym_6589).1 aux_sym_7333 h_step_15649
  obtain ⟨u', h_step_2799, hae⟩ := aux_sym_5923 n Y C u v hC aux_sym_6589 h_step_31858
  refine ⟨u', h_step_2799, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.fld_2129, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨aux_sym_9572, aux_sym_10464⟩ := hpos _ hx
        have h_step_21241 := (aux_sym_6077 n s (C.p x) 0 0 (aux_sym_4289 _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end AuxNs5626

theorem AuxNs5626 : auxDef_3917 := by
  exact AuxNs5626.aux_lem_72

end aux_sym_5167.aux_sym_7962.AuxNs289
