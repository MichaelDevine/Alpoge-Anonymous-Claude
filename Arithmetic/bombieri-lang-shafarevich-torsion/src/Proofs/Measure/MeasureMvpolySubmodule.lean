import Proofs.General.AuxLemmas649

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

private def expLogDef_5 (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def expDef_62 (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma aux_lem_8563 (w : ℝ) : ContDiff ℝ ∞ (expLogDef_5 w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma deriv_exp_lem_4 (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma deriv_eq_lem_12 {w : ℝ} (hw : w ≠ 0) : deriv (expLogDef_5 w) = expDef_62 w := by
  funext s
  have h := (((deriv_exp_lem_4 w s).const_add 1).log (by positivity)).const_mul w
  rw [show expLogDef_5 w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, expDef_62]
  field_simp

private lemma deriv_eq_lem_18 {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (expDef_62 w) s = expDef_62 w s * (1 - expDef_62 w s) / w := by
  have h := (deriv_exp_lem_4 w s).div ((deriv_exp_lem_4 w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show expDef_62 w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma aux_lt_lem_1112 (w s : ℝ) : 0 < expDef_62 w s := by
  unfold expDef_62; positivity

private lemma aux_lt_lem_732 (w s : ℝ) : expDef_62 w s < 1 := by
  unfold expDef_62
  rw [div_lt_one (by positivity)]
  linarith

private lemma aux_le_lem_2270 {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ expLogDef_5 w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma aux_le_lem_7360 {w : ℝ} (hw : 0 < w) (s : ℝ) : s - expLogDef_5 w s ≤ 0 := by
  unfold expLogDef_5
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma log_le_lem_55 {w s : ℝ} (hw : 0 < w) (h : expDef_62 w s ≤ 1 / 2) :
    expLogDef_5 w s ≤ w * Real.log 2 := by
  unfold expDef_62 at h
  unfold expLogDef_5
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma exp_le_lem_264 {w s : ℝ} (h : 1 / 2 ≤ expDef_62 w s) : 1 ≤ Real.exp (s / w) := by
  unfold expDef_62 at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma aux_le_lem_3464 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expDef_62 w s) : 0 ≤ s := by
  have h1 := exp_le_lem_264 h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma log_le_lem_431 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expDef_62 w s) :
    -(w * Real.log 2) ≤ s - expLogDef_5 w s := by
  have h1 := exp_le_lem_264 h
  unfold expLogDef_5
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma log_lt_lem_25 {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < expDef_62 w s)
    (h₂ : expDef_62 w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold expDef_62 at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have aux_sym_3785 : ε < 1 / 2 := by nlinarith
  have aux_sym_10764 : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have aux_sym_9303 : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 aux_sym_10764
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma deriv_eq_of_complex_norm_lem_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have aux_sym_398 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_step_46627
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (h_step_46627.differentiableAt (by norm_num))
  rw [aux_sym_398.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma deriv_eq_of_complex_norm_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have aux_sym_398 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_step_46627
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_step_46627.differentiableAt (by norm_num))
  rw [aux_sym_398.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma aux_eq_lem_13675 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    aux_sym_3547 (f - h) y v = aux_sym_3547 f y v - aux_sym_3547 h y v := by
  simp only [aux_sym_3547, deriv_eq_of_complex_norm_lem_3 hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma aux_eq_lem_15540 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    aux_sym_3547 (f + h) y v = aux_sym_3547 f y v + aux_sym_3547 h y v := by
  simp only [aux_sym_3547, deriv_eq_of_complex_norm_lem_2 hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma complex_continuous_lem_16 {N : ℕ} {t : AuxStruct22 N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : AuxStruct22 N → AuxStruct22 N} (aux_sym_6589 : Continuous v) :
    ContinuousOn (fun y => ‖aux_sym_310 (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply aux_sym_6589.continuousOn
  have h2 := hD.clm_apply (aux_sym_6589.const_smul I).continuousOn
  simp only [aux_sym_310]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma continuous_lem_26 {N : ℕ} : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma complex_ne_zero_of_submodule_deriv_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (aux_sym_8036 : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, aux_sym_310 (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have h_step_25383 : ∀ v, aux_sym_310 (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [aux_sym_310, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have aux_sym_2955 : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v aux_sym_6589 => by
        have h_step_41930 : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [aux_sym_2955, map_add, map_smul D c.re v, map_smul D c.im (I • v), aux_sym_6589.1, aux_sym_6589.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, aux_sym_2955 c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), h_step_41930, map_neg, aux_sym_6589.1, aux_sym_6589.2]; simp }
  by_contra h
  push Not at h
  have h_step_12165 : s ⊆ W := fun v aux_sym_6589 => by
    have h0 := h v aux_sym_6589
    rw [h_step_25383] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have aux_sym_8919 := congrArg Complex.re h1
    have aux_sym_6739 := congrArg Complex.im h1
    simp at aux_sym_8919 aux_sym_6739
    exact ⟨aux_sym_8919, aux_sym_6739⟩
  exact aux_sym_8036 (Submodule.span_le.mpr h_step_12165 hV).1

private lemma le_of_continuous_compact_lem {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, aux_sym_2099⟩ := hS.exists_isMinOn aux_sym_8036 (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy h_step_40749 => ?_⟩
  have := isMinOn_iff.mp aux_sym_2099 y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma complex_ne_zero_lem_21 {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.aux_sym_8060, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.aux_sym_8060) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.aux_sym_8060 | aux_sym_1914 z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < aux_sym_1914 y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (aux_sym_1914 y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [aux_sym_1914, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * aux_sym_1914 y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma aux_lem_5155 {N : ℕ} {f h : AuxStruct22 N → ℝ} (hf : auxDef_262 f) (hh : auxDef_262 h) :
    auxDef_262 (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma aux_lem_11119 {N : ℕ} {f h : AuxStruct22 N → ℝ} (hf : auxDef_262 f) (hh : auxDef_262 h) :
    auxDef_262 (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem aux_lem_17411 : auxDef_11873 := by
  intro h_step_33614 h_step_28269 h_step_41740 h_step_5485 aux_sym_9179 h_step_14892 N n C δ φ ψ η hn hη hφ hψ h_step_7747
  obtain ⟨h_step_13378, h_step_28861⟩ := hφ
  have h_step_34186 := h_step_41740 N n C.toCone
  have h_step_10306 : ∀ y ∈ C.aux_sym_8060, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (AuxStruct22 N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have h_step_43082 : ∀ {f : AuxStruct22 N → ℝ}, auxDef_262 f → ∀ {y : AuxStruct22 N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (AuxStruct22 N) := {y ∈ C.aux_sym_8060 | aux_sym_1914 y = 1} with h_step_38171
  have h_step_1856 : IsCompact S := h_step_34186.1
  have h_step_27074 : S ⊆ C.aux_sym_8060 := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => h_step_10306 y hy.1
  obtain ⟨ε₁, hε₁, h_step_5502⟩ := (h_step_14892 N n C δ hn).2.2.2 φ h_step_13378 S h_step_27074 h_step_1856 (fun y hy => h_step_28861 y hy.1)
  have h_step_9812 := h_step_5502.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (h_step_13378.1.continuousOn.mono hS0)
  set K : Set (AuxStruct22 N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with h_step_23840
  have h_step_6675 : IsCompact K :=
    h_step_1856.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed h_step_1856.isClosed isClosed_Iic) inter_subset_left
  have h_step_28159 : K ⊆ C.aux_sym_8060 := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, h_step_31453⟩ := (h_step_14892 N n C δ hn).2.2.2 ψ hψ K h_step_28159 h_step_6675 (fun y hy => h_step_7747 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have h_step_36771 := h_step_31453.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with h_step_53555
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have h_step_28189 : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have h_step_42886 : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, h_step_30961, h_step_25733, h_step_21957⟩ := h_step_5485 N n C.toCone (ψ - φ) (aux_lem_11119 hψ h_step_13378) η₁ hη₁
  set ψ₁ := ψ + g with h_step_10680
  have h_step_42347 : auxDef_262 ψ₁ := aux_lem_5155 hψ h_step_30961
  set t := φ - ψ₁ with h_step_40009
  have h_step_7440 : auxDef_262 t := aux_lem_11119 h_step_13378 h_step_42347
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [h_step_40009, h_step_10680, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (aux_sym_9179 N n C δ φ h_step_13378).2.1
  obtain ⟨b₂, hb₂⟩ := (aux_sym_9179 N n C δ ψ₁ h_step_42347).2.1
  set B := |b₁| + |b₂| with h_step_18648
  have hB : 0 ≤ B := by positivity
  have h_step_38784 : ∀ y ∈ C.aux_sym_8060, ∀ V, 0 ≤ aux_decl_566 y V := fun y hy V => (((h_step_28269 N 0).2 y (h_step_10306 y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.aux_sym_8060, ∀ V, |aux_sym_3547 φ y V - aux_sym_3547 ψ₁ y V| ≤ B * aux_decl_566 y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := h_step_38784 y hy V
    calc |aux_sym_3547 φ y V - aux_sym_3547 ψ₁ y V| ≤ |aux_sym_3547 φ y V| + |aux_sym_3547 ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * aux_decl_566 y V + b₂ * aux_decl_566 y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * aux_decl_566 y V + |b₂| * aux_decl_566 y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * aux_decl_566 y V := by rw [h_step_18648]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := h_step_34186.2.1
  set aux_sym_5600 : Fin R → AuxStruct22 N → AuxStruct22 N := fun i y l => MvPolynomial.eval y (σ i l) with h_step_27226
  have h_step_22279 : ∀ y ∈ C.aux_sym_8060, ∀ i, C.AuxNs410 y (aux_sym_5600 i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have h_step_35853 : ∀ i, Continuous (aux_sym_5600 i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : AuxStruct22 N → ℝ := fun y => ∑ i, ‖aux_sym_310 (fun z => (t z : ℂ)) y (aux_sym_5600 i y)‖ ^ 2 with h_step_45036
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => complex_continuous_lem_16 h_step_7440.1 (h_step_35853 i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have h_step_5230 : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy h_step_40749
    have hy0 := h_step_10306 y hy.1
    obtain ⟨V, h_step_43910, hV⟩ := h_step_21957 y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (h_step_43082 h_step_7440 hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, aux_sym_6589⟩ := complex_ne_zero_of_submodule_deriv_lem hdiff ((hσ y hy.1 V).1 h_step_43910) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr aux_sym_6589) 2⟩
  obtain ⟨τ₀, h_step_13602, m, hm, h_step_1237⟩ := le_of_continuous_compact_lem h_step_1856 (h_step_7440.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) h_step_5230
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, aux_decl_566 y (aux_sym_5600 i y) ≤ F := by
    obtain ⟨F, hF⟩ := h_step_1856.exists_bound_of_continuousOn (f := fun y => ∑ i, aux_sym_1914 (aux_sym_5600 i y))
      (continuous_finsetSum _ fun i _ => continuous_lem_26.comp (h_step_35853 i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, aux_decl_566 y (aux_sym_5600 i y) ≤ ∑ i, aux_sym_1914 (aux_sym_5600 i y) := Finset.sum_le_sum fun i _ => by
          have := (((h_step_28269 N 0).2 y (h_step_10306 y hy.1)).2 (aux_sym_5600 i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with h_step_20120
  have h_step_30115 : 0 < ε₃ := lt_min hε₁ hε₂
  have h_step_17421 : ε₃ ≤ ε₁ := min_le_left _ _
  have h_step_15738 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with h_step_14735
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have h_step_24499 : ε ≤ 1 / 4 := min_le_left _ _
  have h_step_47461 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with h_step_47527
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with h_step_28113
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with h_step_21501
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have h_step_44696 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_step_35803 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have h_step_31256 : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have h_step_11388 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_step_12626 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left h_step_11388 hw.le
  have hκ : ContDiff ℝ ∞ (expLogDef_5 w) := aux_lem_8563 w
  set χ : AuxStruct22 N → ℝ := φ - expLogDef_5 w ∘ t with h_step_8569
  have h_step_30749 : ∀ z, χ z = φ z - expLogDef_5 w (t z) := fun z => rfl
  have h_step_618 : auxDef_262 χ := ⟨h_step_13378.1.sub (hκ.comp_contDiffOn h_step_7440.1), fun c y hc => by
    rw [h_step_30749, h_step_30749, h_step_13378.2 c y hc, h_step_7440.2 c y hc]⟩
  have h_step_2902 : ∀ y, y ≠ 0 → ∀ V, aux_sym_3547 χ y V = aux_sym_3547 φ y V - expDef_62 w (t y) * (aux_sym_3547 φ y V - aux_sym_3547 ψ₁ y V) -
      expDef_62 w (t y) * (1 - expDef_62 w (t y)) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have h_step_38926 : ContDiffAt ℝ 2 (expLogDef_5 w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : aux_sym_3547 χ y V = aux_sym_3547 φ y V - aux_sym_3547 (expLogDef_5 w ∘ t) y V :=
      aux_eq_lem_13675 (h_step_43082 h_step_13378 hy) (h_step_38926.comp y (h_step_43082 h_step_7440 hy)) V
    have h2' := h_step_33614.2.2.1 (AuxStruct22 N) (expLogDef_5 w) t y V (h_step_43082 h_step_7440 hy) h_step_38926
    have h3 : aux_sym_3547 t y V = aux_sym_3547 φ y V - aux_sym_3547 ψ₁ y V := aux_eq_lem_13675 (h_step_43082 h_step_13378 hy) (h_step_43082 h_step_42347 hy) V
    rw [deriv_eq_lem_12 hw.ne', deriv_eq_lem_18 hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have aux_sym_4336 : ∀ y, y ≠ 0 → ∀ V, C.aux_sym_198 δ χ y V = (1 - expDef_62 w (t y)) * C.aux_sym_198 δ φ y V +
      expDef_62 w (t y) * C.aux_sym_198 δ ψ₁ y V -
      expDef_62 w (t y) * (1 - expDef_62 w (t y)) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [aux_sym_1527.aux_sym_198]
    rw [h_step_2902 y hy V]
    ring
  have h_step_12021 : ∀ y ∈ S, C.auxDef_2433 δ χ y := by
    intro y hy
    have hy0 := h_step_10306 y hy.1
    have h_step_41741 := aux_lt_lem_1112 w (t y)
    have h_step_32984 := aux_lt_lem_732 w (t y)
    set lam := expDef_62 w (t y) with aux_sym_6910
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg h_step_41741.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine h_step_9812 y hy hy.1 χ ?_ ?_
      · have := log_le_lem_55 hw (s := t y) (by linarith)
        rw [h_step_30749]
        linarith
      · intro V _
        rw [h_step_2902 y hy0 V]
        have hf := h_step_38784 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * aux_decl_566 y V) ≤ ε₁ * aux_decl_566 y V := by
          calc lam * (B * aux_decl_566 y V) ≤ ε * (B * aux_decl_566 y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * aux_decl_566 y V := by ring
            _ ≤ (ε₃ / 2) * aux_decl_566 y V := mul_le_mul_of_nonneg_right h_step_47461 hf
            _ ≤ ε₁ * aux_decl_566 y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd h_step_41741.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have aux_sym_9449 : 0 ≤ t y := aux_le_lem_3464 hw (by linarith)
      have hg := abs_le.mp (h_step_25733 y hy0).1
      have h_step_15471 : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine h_step_36771 y h_step_15471 hy.1 χ ?_ ?_
      · have := log_le_lem_431 hw (s := t y) (by linarith)
        rw [h_step_30749]
        linarith [htv y]
      · intro V _
        rw [h_step_2902 y hy0 V]
        have hf := h_step_38784 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h_step_36998 : aux_sym_3547 ψ₁ y V = aux_sym_3547 ψ y V + aux_sym_3547 g y V := aux_eq_lem_15540 (h_step_43082 hψ hy0) (h_step_43082 h_step_30961 hy0) V
        have hgl := (abs_le.mp ((h_step_25733 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * aux_decl_566 y V) ≤ (ε₂ / 2) * aux_decl_566 y V := by
          calc (1 - lam) * (B * aux_decl_566 y V) ≤ ε * (B * aux_decl_566 y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * aux_decl_566 y V := by ring
            _ ≤ (ε₃ / 2) * aux_decl_566 y V := mul_le_mul_of_nonneg_right h_step_47461 hf
            _ ≤ (ε₂ / 2) * aux_decl_566 y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * aux_decl_566 y V ≤ (ε₂ / 2) * aux_decl_566 y V := mul_le_mul_of_nonneg_right h_step_28189 hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := log_lt_lem_25 hw hε hA hB'
    have h_step_33559 : m ≤ P y := h_step_1237 y hy (by linarith)
    have h_step_19203 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have aux_sym_805 : ∀ i, C.aux_sym_198 δ χ y (aux_sym_5600 i y) ≤
        B * aux_decl_566 y (aux_sym_5600 i y) - lam * (1 - lam) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y (aux_sym_5600 i y)‖ ^ 2 := by
      intro i
      rw [aux_sym_4336 y hy0]
      have hf := h_step_38784 y hy.1 (aux_sym_5600 i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (aux_sym_5600 i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (aux_sym_5600 i y)).1).2
      have h_step_48525 : b₁ * aux_decl_566 y (aux_sym_5600 i y) ≤ |b₁| * aux_decl_566 y (aux_sym_5600 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * aux_decl_566 y (aux_sym_5600 i y) ≤ |b₂| * aux_decl_566 y (aux_sym_5600 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * aux_decl_566 y (aux_sym_5600 i y) := by positivity
      have hb2 : 0 ≤ |b₂| * aux_decl_566 y (aux_sym_5600 i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans h_step_48525) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') h_step_41741.le, mul_nonneg h_step_41741.le hb1,
        mul_le_mul_of_nonneg_right h_step_32984.le hb2]
    have hsum : ∑ i, C.aux_sym_198 δ χ y (aux_sym_5600 i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.aux_sym_198 δ χ y (aux_sym_5600 i y)
          ≤ ∑ i, (B * aux_decl_566 y (aux_sym_5600 i y) -
              lam * (1 - lam) / w * ‖aux_sym_310 (fun z => (t z : ℂ)) y (aux_sym_5600 i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => aux_sym_805 i
        _ = B * ∑ i, aux_decl_566 y (aux_sym_5600 i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have aux_sym_2568 : ∑ i, aux_decl_566 y (aux_sym_5600 i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul h_step_19203 h_step_33559 hm.le hk
            linarith [mul_le_mul_of_nonneg_left aux_sym_2568 hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((h_step_14892 N n C δ hn).2.2.1 χ h_step_618 y hy.1).2.2 (aux_sym_5600 i y) (h_step_22279 y hy.1 i) hi
  have h_step_35844 : C.auxDef_8313 δ χ := by
    refine ⟨h_step_618, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := complex_ne_zero_lem_21 C.toCone (fun z hz c hc => ((h_step_34186.2.2 z hz).1 c hc).1) hy
    exact ((h_step_14892 N n C δ hn).2.2.1 χ h_step_618 y' hy'.1).1 c hc (h_step_12021 y' hy')
  refine ⟨χ, h_step_35844, fun y hy => ⟨?_, ?_⟩⟩
  · rw [h_step_30749]
    linarith [aux_le_lem_2270 hw.le (t y)]
  · rw [h_step_30749]
    have h1 := aux_le_lem_7360 hw (t y)
    have hg := abs_le.mp (h_step_25733 y (h_step_10306 y hy)).1
    linarith [htv y]

end aux_sym_5167.AuxNs5459.AuxNs376
