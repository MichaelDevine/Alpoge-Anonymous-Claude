import Proofs.Measure.MeasureComplexDeriv3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureMatrixNs11

open aux_sym_5167.AuxNs5459 aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs4

variable {n : ℕ}

theorem aux_lem_2878 : ContDiff ℝ ∞ (fun v : AuxStruct22 n => aux_sym_1914 v) := by
  unfold aux_sym_1914
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem of_continuous_lem_7 {Ω : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} (h_step_54887 : IsOpen Ω)
    (hw : ContinuousOn w Ω) : AuxNs4801 Ω w := by
  refine ⟨hw.upperSemicontinuousOn, fun y hy => ⟨w y - 1, ?_⟩⟩
  exact ((hw.continuousAt (h_step_54887.mem_nhds hy)).eventually (lt_mem_nhds (sub_one_lt (w y)))).mono
    fun z hz => hz.le

theorem aux_lem_11343 (hP : auxDef_10703) {Ω : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} (h_step_54887 : IsOpen Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (h_step_2902 : ∀ y ∈ Ω, ∀ u, 0 ≤ aux_sym_3547 w y u) : complexDistDef_23 Ω w := by
  refine (hP n Ω w h_step_54887 (of_continuous_lem_7 h_step_54887 hw.continuousOn)).1 ?_
  intro y hy ψ hψ hmax u
  have hwy : ContDiffAt ℝ 2 w y := (hw.contDiffAt (h_step_54887.mem_nhds hy)).of_le (by simp)
  exact (h_step_2902 y hy u).trans (aux_le_lem_8248 hwy (hψ.contDiffAt.of_le (by simp)) hmax u)

theorem aux_eq_lem_7565 (hL : matrixComplexAnalyticDef_2) (y x u : AuxStruct22 n) : aux_sym_3547 (fun z => aux_sym_1914 (z - y)) x u = aux_sym_1914 u := by
  have h := hL.2.1 (AuxStruct22 n) (AuxStruct22 n) aux_sym_1914 (fun z => z - y) x u
    ((aux_lem_2878 (n := n)).contDiffAt.of_le (by simp)) (analyticAt_id.sub analyticAt_const)
  have hd : fderiv ℂ (fun z : AuxStruct22 n => z - y) x = ContinuousLinearMap.id ℂ (AuxStruct22 n) := by
    rw [fderiv_sub_const, fderiv_fun_id]
  rw [hd] at h
  simpa [Function.comp_def, hL.2.2.2 n] using h

theorem norm_le_lem_248 (x u : AuxStruct22 n) : ‖star x ⬝ᵥ u‖ ^ 2 ≤ aux_sym_1914 x * aux_sym_1914 u := by
  have h1 : ‖star x ⬝ᵥ u‖ ≤ ∑ i, ‖x i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have h3 : (∑ i, ‖x i‖ * ‖u i‖) ^ 2 ≤ aux_sym_1914 x * aux_sym_1914 u := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun i => ‖x i‖) (fun i => ‖u i‖)
    simpa [aux_sym_1914] using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h3

theorem log_le_lem_214 (hL : matrixComplexAnalyticDef_2) {ε : ℝ} (hε : 0 < ε) (x u : AuxStruct22 n) :
    0 ≤ aux_sym_3547 (fun z => Real.log (aux_sym_1914 z + ε ^ 2)) x u := by
  have hN : 0 ≤ aux_sym_1914 x := Finset.sum_nonneg fun i _ => by positivity
  have hpos : 0 < aux_sym_1914 x + ε ^ 2 := by positivity
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => Real.log (t + ε ^ 2)) (aux_sym_1914 x) :=
    (Real.contDiffAt_log.mpr hpos.ne').comp (aux_sym_1914 x) (contDiffAt_id.add contDiffAt_const)
  have h := hL.2.2.1 (AuxStruct22 n) (fun t : ℝ => Real.log (t + ε ^ 2)) aux_sym_1914 x u
    ((aux_lem_2878 (n := n)).contDiffAt.of_le (by simp)) hχ
  have aux_sym_1538 : deriv (fun t : ℝ => Real.log (t + ε ^ 2)) = fun t => (t + ε ^ 2)⁻¹ := by
    funext t
    rw [deriv_comp_add_const, Real.deriv_log]
  have aux_sym_5488 : deriv (deriv fun t : ℝ => Real.log (t + ε ^ 2)) (aux_sym_1914 x) = -((aux_sym_1914 x + ε ^ 2) ^ 2)⁻¹ := by
    rw [aux_sym_1538, deriv_comp_add_const, deriv_inv]
  rw [show (fun z => Real.log (aux_sym_1914 z + ε ^ 2)) = (fun t : ℝ => Real.log (t + ε ^ 2)) ∘ aux_sym_1914 from rfl, h,
    aux_sym_5488, aux_sym_1538, (hL.2.2.2 n x u).1, (hL.2.2.2 n x u).2]
  have hcs := norm_le_lem_248 x u
  have hu : 0 ≤ aux_sym_1914 u := Finset.sum_nonneg fun i _ => by positivity
  have key : aux_sym_1914 x * aux_sym_1914 u ≤ (aux_sym_1914 x + ε ^ 2) * aux_sym_1914 u := by nlinarith
  rw [neg_mul, ← sub_eq_add_neg, sub_nonneg]
  calc ((aux_sym_1914 x + ε ^ 2) ^ 2)⁻¹ * ‖star x ⬝ᵥ u‖ ^ 2 ≤ ((aux_sym_1914 x + ε ^ 2) ^ 2)⁻¹ * ((aux_sym_1914 x + ε ^ 2) * aux_sym_1914 u) :=
        mul_le_mul_of_nonneg_left (hcs.trans key) (by positivity)
    _ = (aux_sym_1914 x + ε ^ 2)⁻¹ * aux_sym_1914 u := by field_simp

theorem eq_of_nhds_lem_4 {f₁ f₂ : AuxStruct22 n → ℝ} {y : AuxStruct22 n} (h : f₁ =ᶠ[𝓝 y] f₂) (u : AuxStruct22 n) :
    aux_sym_3547 f₁ y u = aux_sym_3547 f₂ y u := by
  unfold aux_sym_3547
  rw [h.fderiv.fderiv_eq]

private def complexDef_220 : ℂ →L[ℂ] AuxStruct22 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

theorem norm_log_eq_zero_of_complex_lem (hL : matrixComplexAnalyticDef_2) {w : ℂ} (hw : w ≠ 0) (c : ℂ) :
    aux_sym_3547 (fun z : ℂ => Real.log (‖z‖ ^ 2)) w c = 0 := by
  set ι := complexDef_220
  have hN : (fun z : ℂ => ‖z‖ ^ 2) = aux_sym_1914 ∘ ι := by
    funext z
    simp [aux_sym_1914, ι, complexDef_220]
  have h_step_2902 : aux_sym_3547 (fun z : ℂ => ‖z‖ ^ 2) w c = ‖c‖ ^ 2 := by
    rw [hN, hL.2.1 ℂ (AuxStruct22 1) aux_sym_1914 ι w c ((aux_lem_2878 (n := 1)).contDiffAt.of_le (by simp))
      (ι.analyticAt w), ι.fderiv, (hL.2.2.2 1 (ι w) (ι c)).1]
    simp [aux_sym_1914, ι, complexDef_220]
  have hG : Differentiable ℝ (fun p : AuxStruct22 1 => (aux_sym_1914 p : ℂ)) :=
    (ofRealCLM.contDiff.comp (aux_lem_2878 (n := 1))).differentiable (by simp)
  have h_step_25383 : aux_sym_310 (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) w c = star (ι w) ⬝ᵥ ι c := by
    rw [← (hL.2.2.2 1 (ι w) (ι c)).2]
    have hcomp : (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) = (fun p : AuxStruct22 1 => (aux_sym_1914 p : ℂ)) ∘ (ι.restrictScalars ℝ) := by
      funext z
      simp [aux_sym_1914, ι, complexDef_220]
    unfold aux_sym_310
    rw [hcomp, fderiv_comp w (hG _) (ι.restrictScalars ℝ).differentiableAt, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      map_smul]
  have aux_sym_1515 : ‖star (ι w) ⬝ᵥ ι c‖ ^ 2 = ‖w‖ ^ 2 * ‖c‖ ^ 2 := by
    simp [dotProduct, ι, complexDef_220, mul_pow]
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have h := hL.2.2.1 ℂ Real.log (fun z : ℂ => ‖z‖ ^ 2) w c ((contDiff_norm_sq ℂ).contDiffAt)
    (Real.contDiffAt_log.mpr hpos.ne')
  rw [show (fun z : ℂ => Real.log (‖z‖ ^ 2)) = Real.log ∘ (fun z : ℂ => ‖z‖ ^ 2) from rfl, h, h_step_2902]
  rw [h_step_25383, aux_sym_1515, Real.deriv_log', deriv_inv]
  field_simp
  ring

theorem norm_exp_of_complex_lem_6 (hL : matrixComplexAnalyticDef_2) (hH : AuxNs2591) (hP : auxDef_10703) {Ω : Set (AuxStruct22 n)}
    (h_step_54887 : IsOpen Ω) {h : AuxStruct22 n → ℂ} (hh : DifferentiableOn ℂ h Ω) {v : AuxStruct22 n → ℝ}
    (aux_sym_6589 : ContDiffOn ℝ ∞ v Ω) {Λ : ℝ} (hΛ : ∀ x ∈ Ω, ∀ u, aux_sym_3547 v x u ≤ Λ * aux_sym_1914 u) (y : AuxStruct22 n) :
    complexDistDef_23 Ω (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) := by
  have han : AnalyticOnNhd ℂ h Ω := ((hH n Ω h_step_54887).1 h hh).1
  have h_step_7629 : ContDiffOn ℝ ∞ h Ω := fun z hz =>
    ((han z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have h_step_36865 : ContDiff ℝ ∞ (fun z : AuxStruct22 n => aux_sym_1914 (z - y)) := aux_lem_2878.comp (contDiff_id.sub contDiff_const)
  have hE : ContDiffOn ℝ ∞ (fun z => -v z + Λ * aux_sym_1914 (z - y)) Ω :=
    aux_sym_6589.neg.add (contDiffOn_const.mul h_step_36865.contDiffOn)
  have hW : ContDiffOn ℝ ∞ (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) Ω :=
    ((contDiff_norm_sq ℂ).comp_contDiffOn h_step_7629).mul (Real.contDiff_exp.comp_contDiffOn hE)
  refine aux_lem_11343 hP h_step_54887 hW fun z hz u => ?_
  have h_step_45960 : Ω ∈ 𝓝 z := h_step_54887.mem_nhds hz
  have h_step_52757 : ContDiffAt ℝ 2 (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) z :=
    (hW.contDiffAt h_step_45960).of_le (by simp)
  by_cases h0 : h z = 0
  · refine aux_le_lem_1226 h_step_52757 (Filter.Eventually.of_forall fun x => ?_) u
    dsimp only
    rw [h0, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · set f₁ : AuxStruct22 n → ℝ := fun x => Real.log (‖h x‖ ^ 2)
    set f₂ : AuxStruct22 n → ℝ := fun x => (-1) * v x
    set f₃ : AuxStruct22 n → ℝ := fun x => Λ * aux_sym_1914 (x - y)
    have h_step_46627 : ContDiffAt ℝ 2 h z := (h_step_7629.contDiffAt h_step_45960).of_le (by simp)
    have hpos : 0 < ‖h z‖ ^ 2 := by positivity
    have h_step_11475 : ContDiffAt ℝ 2 (fun w : ℂ => Real.log (‖w‖ ^ 2)) (h z) :=
      (Real.contDiffAt_log.mpr hpos.ne').comp (h z) (contDiff_norm_sq ℂ).contDiffAt
    have h₁ : ContDiffAt ℝ 2 f₁ z := h_step_11475.comp z h_step_46627
    have h_step_27208 : ContDiffAt ℝ 2 v z := (aux_sym_6589.contDiffAt h_step_45960).of_le (by simp)
    have h₂ : ContDiffAt ℝ 2 f₂ z := contDiffAt_const.mul h_step_27208
    have h₃ : ContDiffAt ℝ 2 f₃ z := contDiffAt_const.mul (h_step_36865.contDiffAt.of_le (by simp))
    have heq : (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * aux_sym_1914 (z - y))) =ᶠ[𝓝 z]
        Real.exp ∘ (f₁ + (f₂ + f₃)) := by
      filter_upwards [(han z hz).continuousAt.eventually_ne h0] with x hx
      have hx2 : 0 < ‖h x‖ ^ 2 := by positivity
      simp only [Function.comp_apply, Pi.add_apply, f₁, f₂, f₃, Real.exp_add, Real.exp_log hx2]
      congr 2
      ring_nf
    rw [eq_of_nhds_lem_4 heq u, hL.2.2.1 (AuxStruct22 n) Real.exp (f₁ + (f₂ + f₃)) z u (h₁.add (h₂.add h₃)) Real.contDiff_exp.contDiffAt,
      Real.deriv_exp, Real.deriv_exp, aux_eq_lem_15540 (g := f₂ + f₃) h₁ (h₂.add h₃), aux_eq_lem_15540 h₂ h₃]
    have l₁ : aux_sym_3547 f₁ z u = 0 := by
      rw [show f₁ = (fun w : ℂ => Real.log (‖w‖ ^ 2)) ∘ h from rfl,
        hL.2.1 (AuxStruct22 n) ℂ _ h z u h_step_11475 (han z hz), norm_log_eq_zero_of_complex_lem hL h0]
    have l₂ : aux_sym_3547 f₂ z u = -aux_sym_3547 v z u := by
      rw [aux_eq_lem_3933 h_step_27208]; ring
    have l₃ : aux_sym_3547 f₃ z u = Λ * aux_sym_1914 u := by
      rw [aux_eq_lem_3933 (h_step_36865.contDiffAt.of_le (by simp)), aux_eq_lem_7565 hL]
    rw [l₁, l₂, l₃]
    have := hΛ z hz u
    have hex := Real.exp_pos ((f₁ + (f₂ + f₃)) z)
    have : 0 ≤ Real.exp ((f₁ + (f₂ + f₃)) z) * (0 + (-aux_sym_3547 v z u + Λ * aux_sym_1914 u)) :=
      mul_nonneg hex.le (by linarith)
    nlinarith [sq_nonneg ‖aux_sym_310 (fun x => (((f₁ + (f₂ + f₃)) x : ℝ) : ℂ)) z u‖]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureMatrixNs11
