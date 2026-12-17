import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs2371

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open AuxNs5459 (AuxStruct22 aux_sym_1914 aux_sym_3547)

theorem aux_decl_414 {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem le_of_deriv_norm_lem (aux_sym_6199 : AuxStruct41) {n : ℕ} (θ τ : AuxStruct22 n → ℝ) (y v : AuxStruct22 n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (h_step_54337 : 0 ≤ θ y) (h_step_37396 : θ y ≤ 1)
    (hP : 1 ≤ P) (h_step_31128 : 0 ≤ τ y) (h_step_27790 : τ y ≤ P)
    (h_step_21054 : ‖fderiv ℝ θ y‖ ≤ P) (h_step_35167 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (h_step_7975 : ‖fderiv ℝ τ y‖ ≤ P) (h_step_28246 : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    aux_sym_3547 (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * aux_sym_1914 v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have aux_sym_1538 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have aux_sym_5488 : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [aux_sym_1538]; simp; ring
  have h_step_17435 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have aux_sym_8200 := (aux_sym_6199.second.fld_240 n (fun z => θ z ^ 3) τ 0 y v h_step_17435 hτ).2.2.2.2
  have h_step_32201 : aux_sym_3547 (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * aux_sym_3547 θ y v + 6 * θ y * ‖complexDef_197 θ y v‖ ^ 2 := by
    have := aux_sym_6199.aux_sym_3547.2.2.1 (AuxStruct22 n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [aux_sym_5488, aux_sym_1538] at this
    exact this
  have hr : complexDef_197 (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v := by
    have := aux_sym_6199.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [aux_sym_1538] at this
    exact this
  rw [h_step_32201, hr] at aux_sym_8200
  rw [aux_sym_8200]
  have h_step_23886 := (aux_sym_6199.second.fld_149 n θ θ y v).1
  have h_step_10156 := (aux_sym_6199.second.fld_149 n τ τ y v).1
  have h_step_52897 := (aux_sym_6199.first.bound n θ y v v).1
  have h_step_3618 := (aux_sym_6199.first.bound n τ y v v).1
  have hN := (aux_sym_6199.first.bound n θ y v v).2.2.1
  have aux_sym_8919 : (((3 * θ y ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v * conj (complexDef_197 τ y v)).re ≤
      3 * θ y ^ 2 * (‖complexDef_197 θ y v‖ * ‖complexDef_197 τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖complexDef_197 θ y v‖
  set Y := ‖complexDef_197 τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have h_step_54353 : 0 ≤ X := norm_nonneg _
  have h_step_33655 : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have h_step_52942 : X ≤ P * s := h_step_52897.trans (mul_le_mul_of_nonneg_right h_step_21054 hs)
  have h_step_28053 : Y ≤ P * s := h_step_3618.trans (mul_le_mul_of_nonneg_right h_step_7975 hs)
  have h_step_15127 : |aux_sym_3547 θ y v| ≤ P * s ^ 2 := h_step_23886.trans (mul_le_mul_of_nonneg_right h_step_35167 (by positivity))
  have h_step_42388 : |aux_sym_3547 τ y v| ≤ P * s ^ 2 := h_step_10156.trans (mul_le_mul_of_nonneg_right h_step_28246 (by positivity))
  have aux_sym_8664 : a ^ 3 ≤ a := by nlinarith [mul_nonneg h_step_54337 h_step_54337]
  have aux_sym_2090 : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * aux_sym_3547 τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h_step_42388) (by positivity)).trans
      (mul_le_mul_of_nonneg_right aux_sym_8664 hPs)
  have h_step_23698 : aux_sym_3547 θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h_step_15127) h_step_31128).trans
      (mul_le_mul_of_nonneg_left h_step_27790 hPs)
  have t2 : 3 * a ^ 2 * aux_sym_3547 θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h_step_23698 (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * aux_sym_3547 θ y v * T = 3 * a ^ 2 * (aux_sym_3547 θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ h_step_54353 h_step_52942 2
  have aux_sym_9222 : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 h_step_27790 h_step_31128 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul h_step_52942 h_step_28053 h_step_33655 (by positivity)
  have aux_sym_8421 : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * aux_sym_3547 τ y v + (3 * a ^ 2 * aux_sym_3547 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v * conj (complexDef_197 τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have aux_sym_4200 : a ^ 3 * aux_sym_3547 τ y v + (3 * a ^ 2 * aux_sym_3547 θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v * conj (complexDef_197 τ y v)).re =
        a ^ 3 * aux_sym_3547 τ y v + 3 * a ^ 2 * aux_sym_3547 θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v * conj (complexDef_197 τ y v)).re := by ring
    have h_step_19585 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [aux_sym_4200, h_step_19585]
    linarith [t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_8919]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * aux_sym_1914 v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * aux_sym_1914 v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN h_step_54337) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * aux_sym_1914 v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * aux_sym_1914 v := by ring
  have : a ^ 3 * aux_sym_3547 τ y v + (3 * a ^ 2 * aux_sym_3547 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complexDef_197 θ y v * conj (complexDef_197 τ y v)).re ≤ 16 * P ^ 3 * a * aux_sym_1914 v :=
    hsum.trans hfin
  exact this

theorem aux_decl_21 : auxDef_497 := by
  intro aux_sym_6199 aux_sym_10216 n B Q τ hB hQ h_step_16276 hτ hpos
  obtain ⟨G, h_step_15108, hG, h_step_10104, h_step_32086, h_step_16681, hκs, h_step_47608, h_step_24110, h_step_36648⟩ := aux_sym_10216 n B Q hB hQ h_step_16276
  have h_step_1106 : IsOpen B := hB.1
  obtain ⟨δ, hδ, h_step_49986⟩ := h_step_32086.exists_cthickening_subset_open h_step_1106 h_step_16681
  obtain ⟨θ, hθs, h_step_14683, h_step_7616, h_step_37396⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with h_step_33335
  have h_step_45799 : tsupport θ ⊆ W := by
    rw [tsupport, h_step_7616]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have h_step_16388 : IsCompact (closure W) :=
    (h_step_32086.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have h_step_9734 : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans h_step_49986
  have h_step_382 : W ⊆ B := subset_closure.trans h_step_9734
  have h_step_18235 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have h_step_35890 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => h_step_14683 ⟨y, rfl⟩
  have h_step_16854 : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (h_step_382 (h_step_45799 h)))
  set τ' : AuxStruct22 n → ℝ := fun z => θ z ^ 3 * τ z with h_step_6619
  have h_step_18888 : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ h_step_45799)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have h_step_55607 : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (h_step_1106.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (h_step_382 (h_step_18888 h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have h_step_5739 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (h_step_35890 y).1 3) (hpos y hy).le
    · simp [τ', h_step_16854 y hy]
  have h_step_23857 : auxDef_9720 W τ' :=
    ⟨h_step_55607, h_step_16388.of_isClosed_subset (isClosed_tsupport _) (h_step_18888.trans subset_closure),
      h_step_18888, h_step_5739⟩
  have h_step_12015 : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (h_step_37396 y).mp (subset_closure hy)
    simp [τ', this]
  have h_step_19147 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h_step_47489 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, aux_sym_9197⟩ := h_step_16388.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen h_step_1106 h_step_19147).mono h_step_9734)
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ := h_step_16388.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen h_step_1106 h_step_47489).continuousOn_fderiv_of_isOpen h_step_1106 le_rfl).mono h_step_9734)
  obtain ⟨aux_sym_6164, aux_sym_2909⟩ := h_step_16388.exists_bound_of_continuousOn (hτ.continuousOn.mono h_step_9734)
  obtain ⟨aux_sym_8862, aux_sym_8179⟩ := h_step_16388.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨aux_sym_11020, aux_sym_6041⟩ := h_step_16388.exists_bound_of_continuousOn
    ((hθs.fderiv_right h_step_47489).continuous_fderiv (by simp)).continuousOn
  obtain ⟨aux_sym_10324, h_step_17493⟩ := h_step_16388.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono h_step_9734).inv₀ fun y hy => (hpos y (h_step_9734 hy)).ne')
  set P : ℝ := |C1| + |aux_sym_2246| + |aux_sym_6164| + |aux_sym_8862| + |aux_sym_11020| + 1 with h_step_45036
  have hPs := abs_nonneg C1; have := abs_nonneg aux_sym_2246; have := abs_nonneg aux_sym_6164
  have := abs_nonneg aux_sym_8862; have := abs_nonneg aux_sym_11020
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |aux_sym_10324| + 1 with h_step_7547
  have hD : 0 < D := by positivity
  clear_value D
  have h_step_13612 : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have aux_sym_10106 := h_step_17493 y hy
    have h_step_40749 := hpos y (h_step_9734 hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h_step_40749)] at aux_sym_10106
    exact (inv_le_comm₀ h_step_40749 hD).mp (aux_sym_10106.trans (by linarith [le_abs_self aux_sym_10324]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, h_step_10104, h_step_18235, h_step_16388, h_step_9734, h_step_23857, h_step_12015, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with h_step_20107
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with h_step_23840
  have hK0 : 0 ≤ K := by positivity
  have h_step_52823 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have h_step_40714 : ∀ y ∈ B, ContDiffAt ℝ 2 h_step_15108 y := fun y hy =>
    (hκs.contDiffAt (h_step_1106.mem_nhds hy)).of_le (by simp)
  have h_step_1415 : ∀ y ∈ B, ∀ v, aux_sym_3547 (fun z => K * h_step_15108 z) y v = K * aux_sym_3547 h_step_15108 y v := fun y hy v =>
    (aux_sym_6199.second.fld_240 n h_step_15108 h_step_15108 K y v (h_step_40714 y hy) (h_step_40714 y hy)).2.2.1
  refine ⟨fun z => K * h_step_15108 z, contDiffOn_const.mul hκs, fun y hy => by simp [h_step_47608 y hy],
    fun y hy => ⟨mul_nonneg hK0 (h_step_24110 y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [h_step_1415 y hy v]; exact mul_nonneg hK0 ((h_step_24110 y hy).2 v)
  · have h_step_17361 : y ∈ B \ G := ⟨h_step_382 hy.1, hy.2⟩
    have h1 := (h_step_36648 y h_step_17361).1
    have : -(K * h_step_15108 y) ≤ Real.log ε := by
      have : K * 1 ≤ K * h_step_15108 y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * h_step_15108 y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have h_step_17361 : y ∈ B := h_step_382 hy.1
    have h_step_4077 : y ∈ closure W := subset_closure hy.1
    have h_step_5732 : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have h_step_16417 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (h_step_1106.mem_nhds h_step_17361)).of_le (by simp)
    have hT := aux_sym_2909 y h_step_4077
    rw [Real.norm_eq_abs] at hT
    have hbound := le_of_deriv_norm_lem aux_sym_6199 θ τ y v P h_step_5732 h_step_16417 (h_step_35890 y).1 (h_step_35890 y).2 hP1
      (hpos y h_step_17361).le (by linarith [le_abs_self (τ y), le_abs_self aux_sym_6164])
      (by linarith [aux_sym_8179 y h_step_4077, le_abs_self aux_sym_8862]) (by linarith [aux_sym_6041 y h_step_4077, le_abs_self aux_sym_11020])
      (by linarith [aux_sym_9197 y h_step_4077, le_abs_self C1]) (by linarith [aux_sym_2752 y h_step_4077, le_abs_self aux_sym_2246])
    have hN : 0 ≤ aux_sym_1914 v := le_trans (sq_nonneg _) (aux_sym_6199.first.bound n θ y v v).2.2.1
    have aux_sym_9897 := aux_decl_414 (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (h_step_35890 y).1
      hKM
    have hlv := (h_step_36648 y ⟨h_step_17361, hy.2⟩).2 v
    rw [h_step_1415 y h_step_17361 v]
    have e1 : D⁻¹ * K * θ y ^ 3 * aux_sym_1914 v ≤ τ' y * (K * aux_sym_3547 h_step_15108 y v) := by
      have h := mul_le_mul (h_step_13612 y h_step_4077) hlv hN (hpos y h_step_17361).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (h_step_35890 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right aux_sym_9897 hN
    have : aux_sym_3547 τ' y v ≤ M * θ y * aux_sym_1914 v := by
      simpa [h_step_20107] using hbound
    nlinarith [e1, e2, this]

end AuxNs2371

theorem AuxNs2371 : auxDef_497 := AuxNs2371.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
