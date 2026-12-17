import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixComplexDeriv2
import Proofs.Matrix.MatrixDetComplexEq15
import Proofs.Matrix.MatrixDetComplex37

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

open MatrixComplexNs2 MatrixDetNs34 MatrixDetNs9

private theorem aux_le_lem_10456 {k : ℕ} (M : Fin k → Fin k → ℂ) (l : AuxStruct22 k) :
    |aux_sym_1413 (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold aux_sym_1413
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem norm_le_lem_319 {k : ℕ} (W : AuxStruct22 k) : ‖W‖ ^ 2 ≤ aux_sym_1914 W := by
  have h0 : 0 ≤ aux_sym_1914 W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (aux_sym_1914 W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 W) ^ 2 := by gcongr
    _ = aux_sym_1914 W := Real.sq_sqrt h0

private theorem aux_le_lem_5505 {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, aux_sym_2099⟩ := hK.exists_isMinOn aux_sym_8036 hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => aux_sym_2099 hx⟩

private theorem aux_le_lem_3980 {N : ℕ} {S : Set (AuxStruct22 N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, aux_sym_1914 s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (aux_lem_2878 (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem complex_eq_lem_290 {k : ℕ} (x : AuxStruct22 k) : star x ⬝ᵥ x = (aux_sym_1914 x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', aux_sym_1914]
  push_cast
  rfl

private theorem complex_analytic_lem_80 {k : ℕ} (w : AuxStruct22 k) {f : ℂ → AuxStruct22 k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : AuxStruct22 k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem deriv_of_complex_lem_40 {k : ℕ} (w : AuxStruct22 k) {f : ℂ → AuxStruct22 k} {f' : AuxStruct22 k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def matrixLinearMapRingHomDef {k : ℕ} (l : AuxStruct22 k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => aux_sym_1413 (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [aux_sym_1413]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [aux_sym_1413, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem matrix_eq_of_complex_lem_12 {k : ℕ} (l : AuxStruct22 k) (M : Fin k → Fin k → ℂ) :
    matrixLinearMapRingHomDef l M = aux_sym_1413 (Matrix.of M) l := rfl

private theorem norm_le_lem_188 {k : ℕ} (l : AuxStruct22 k) :
    ‖matrixLinearMapRingHomDef l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, matrix_eq_of_complex_lem_12]; exact aux_le_lem_10456 M l

private theorem matrix_log_ne_zero_of_complex_lem (hL : matrixComplexAnalyticDef_2) {N R : ℕ} {c : AuxStruct22 N → Fin R → Fin R → ℂ}
    {S : Set (AuxStruct22 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : AuxStruct22 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : AuxStruct22 R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (aux_sym_1413 (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, aux_sym_3547 (fun y => Real.log (aux_sym_1413 (Matrix.of (c y))⁻¹ l)) s W ≤ M * aux_sym_1914 W := by
  classical
  let U : Set (AuxStruct22 N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (matrix_det_of_complex_lem_4 hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let aux_sym_7644 : AuxStruct22 N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ aux_sym_7644 U := matrix_complex_of_det_lem (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have h_step_9309 : ∀ y ∈ U, ContDiffAt ℝ ∞ aux_sym_7644 y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have aux_sym_8433 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ aux_sym_7644) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (aux_sym_8433.mono hSU)
  have hcont : ContinuousOn (fun p : AuxStruct22 N × AuxStruct22 R => aux_sym_1413 (Matrix.of (aux_sym_7644 p.1)) p.2)
      (S ×ˢ sphere (0 : AuxStruct22 R) 1) := fun p hp =>
    (of_complex_lem_880 (n := 0) (((h_step_9309 p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, h_step_30578⟩ := aux_le_lem_5505 (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    lt_of_matrix_complex_lem (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have aux_sym_8976 : ∀ s ∈ S, ∀ l : AuxStruct22 R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ aux_sym_1413 (Matrix.of (aux_sym_7644 s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : AuxStruct22 R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := h_step_30578 (s, _) ⟨hs, hu⟩
    rw [hl', norm_eq_of_matrix_complex_lem_2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : AuxStruct22 N → ℝ := fun y => matrixLinearMapRingHomDef l (aux_sym_7644 y)
  have hDs : ContDiffAt ℝ 2 aux_sym_7644 s := (h_step_9309 s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (matrixLinearMapRingHomDef l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := lt_of_matrix_complex_lem (hpos s hs).inv hl
  have aux_sym_5417 : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨aux_sym_5417.comp s hp2, fun W => ?_⟩
  have aux_sym_4336 := hL.2.2.1 (AuxStruct22 N) Real.log p s W hp2 aux_sym_5417
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show aux_sym_3547 (Real.log ∘ p) s W ≤ _
  rw [aux_sym_4336, Real.deriv_log, h2]
  have h_step_21305 : aux_sym_3547 p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((deriv_norm_le_lem (matrixLinearMapRingHomDef l) hDs W).trans ?_)
    gcongr
    · exact norm_le_lem_188 l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have h_step_7295 : m * ‖l‖ ^ 2 ≤ p s := aux_sym_8976 s hs l hl
  have hW := norm_le_lem_319 W
  have hneg : -((p s) ^ 2)⁻¹ * ‖aux_sym_310 (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖aux_sym_310 (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * aux_sym_3547 p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine h_step_21305.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have aux_sym_7333 : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW aux_sym_7333]

private theorem matrix_complex_ne_zero_of_compact_lem (hL : matrixComplexAnalyticDef_2) (hG : sum_aux_7) {N R : ℕ}
    {c : AuxStruct22 N → Fin R → Fin R → ℂ} {S : Set (AuxStruct22 N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : AuxStruct22 N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (aux_sym_8293 : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → AuxStruct22 N) (η : ℂ → AuxStruct22 R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * aux_decl_566 (X z) (deriv X z) ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1413 (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, aux_sym_7333, hM⟩ := matrix_log_ne_zero_of_complex_lem hL hc hS h0 hpos
  obtain ⟨aux_sym_9049, h_step_3262, h_step_48837⟩ := aux_le_lem_3980 hS
  refine ⟨M * aux_sym_9049, mul_nonneg aux_sym_7333 h_step_3262, fun X η z hX hη h_step_41816 ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < aux_sym_1914 (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (aux_sym_1914 (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (aux_sym_1914 (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (aux_sym_1914 (X z) : ℂ)
  have h_step_47166 : φ z = 1 := by simp only [φ, complex_eq_lem_290]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (complex_analytic_lem_80 _ hX).div analyticAt_const hnx
  let Y : ℂ → AuxStruct22 N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [h_step_47166]; exact one_ne_zero)).smul hX
  have h_step_27161 : Y z = a • X z := by simp only [Y, h_step_47166, div_one]
  have h_step_20666 : HasDerivAt φ κ z := (deriv_of_complex_lem_40 _ hX.differentiableAt.hasDerivAt).div_const _
  have aux_sym_5302 : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (h_step_20666.inv (by rw [h_step_47166]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [h_step_47166]; ring
  have h_step_53363 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (aux_sym_5302.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [h_step_47166, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have h_step_5639 : aux_sym_1914 (deriv Y z) = aux_sym_1914 (a • X z) * aux_decl_566 (X z) (deriv X z) := by
    rw [h_step_53363]; exact complex_eq_lem_83 hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with h_step_2375
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with h_step_46911
  set q₀ := aux_sym_1413 C₀ (η z) with h_step_56010
  have hq₀ : 0 < q₀ := lt_of_matrix_complex_lem hC₀ h_step_41816
  have h_step_27546 : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := eq_of_matrix_complex_lem_198 hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := h_step_27546
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have h_step_29346 : aux_sym_1413 C₀⁻¹ ℓ = q₀ := eq_of_matrix_complex_lem_61 hC₀ _
  obtain ⟨hK2, h_step_10229⟩ := hM s ha ℓ hℓ
  set K : AuxStruct22 N → ℝ := fun y => Real.log (aux_sym_1413 (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → AuxStruct22 1 := fun t _ => star ℓ ⬝ᵥ η t
  have h_step_22037 : ∀ t, aux_sym_1914 (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [aux_sym_1914, L]
  have h_step_48446 : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := complex_analytic_lem_80 _ hη
  have h_step_29984 : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => h_step_48446
  have h_step_51729 : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, h_step_27546, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have h_step_39371 : aux_sym_1914 (L z) ≠ 0 := by rw [h_step_22037, h_step_27546]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have h_step_29774 : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have h_step_33477 : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := h_step_29984.contDiffAt.restrict_scalars ℝ
  have h_step_31711 : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have aux_sym_5010 := of_complex_lem_880 h_step_31711 h_step_29774
  have h_step_43379 : aux_sym_1413 (Matrix.of (c (X z))) (η z) = q₀ := by rw [h_step_56010, h_step_2375, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (aux_sym_1413 (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [h_step_43379]; exact hq₀.ne')).comp z aux_sym_5010
  have h_step_42340 : ContDiffAt ℝ 2 (fun w : AuxStruct22 1 => Real.log (aux_sym_1914 w)) (L z) :=
    (Real.contDiffAt_log.2 h_step_39371).comp _ aux_lem_2878.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (aux_sym_1914 (L t))) z := h_step_42340.comp z hL2
  have h_step_21931 : ContDiffAt ℝ 2 K (Y z) := by rw [h_step_27161]; exact hK2
  have h_step_16222 : ContDiffAt ℝ 2 (fun t => K (Y t)) z := h_step_21931.comp z h_step_33477
  have h_step_52673 : aux_sym_3547 (fun t => Real.log (aux_sym_1914 (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (AuxStruct22 1) (fun w => Real.log (aux_sym_1914 w)) L z 1 h_step_42340 h_step_29984
    rw [show (fun t => Real.log (aux_sym_1914 (L t))) = (fun w : AuxStruct22 1 => Real.log (aux_sym_1914 w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) h_step_51729).2 _).1, aux_eq_zero_lem_1850]
  have h_step_20443 : aux_sym_3547 (fun t => K (Y t)) z 1 = aux_sym_3547 K s (deriv Y z) := by
    have h := hL.2.1 ℂ (AuxStruct22 N) K Y z 1 h_step_21931 hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, h_step_27161, fderiv_apply_one_eq_deriv]
  have hsub := aux_eq_lem_13675 hv₁ h_step_16222 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    eventually_nhds_of_matrix_lem_2 (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) aux_sym_8293 hC₀
  have h_step_39829 : Tendsto Y (𝓝 z) (𝓝 s) := h_step_27161 ▸ hY.continuousAt
  have h_step_50420 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [h_step_47166]; exact one_ne_zero)
  have h_step_55943 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    h_step_48446.continuousAt.eventually_ne (by rw [h_step_27546]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (aux_sym_1914 (L t)) - K (Y t) ≤
      Real.log (aux_sym_1413 (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [h_step_39829.eventually hPs, h_step_50420, h_step_55943] with t h_step_26073 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have h_step_51590 := norm_le_lem_248 h_step_26073 ℓ (η t)
    have h_step_47421 : 0 < aux_sym_1413 (Matrix.of (c (Y t)))⁻¹ ℓ := lt_of_matrix_complex_lem h_step_26073.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, h_step_22037, ← Real.log_div hn.ne' h_step_47421.ne']
    exact Real.log_le_log (div_pos hn h_step_47421) ((div_le_iff₀ h_step_47421).2 h_step_51590)
  have heq : Real.log (aux_sym_1914 (L z)) - K (Y z) = Real.log (aux_sym_1413 (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [h_step_22037, h_step_27546, h_step_27161, ← h_step_2375, h_step_29346, h_step_43379, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := le_of_eventually_nhds_lem_5 hu2 (hv₁.sub h_step_16222) hle heq 1
  have h_step_38784 : 0 ≤ aux_decl_566 (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have h_step_33768 : aux_sym_1914 s ≤ aux_sym_9049 := h_step_48837 s ha
  have hKW := h_step_10229 (deriv Y z)
  rw [hsub, h_step_52673, h_step_20443] at hcmp
  rw [h_step_5639] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_33768 aux_sym_7333) h_step_38784]

theorem aux_lem_6118 : auxDef_4366 := by
  unfold auxDef_4366 matrixComplexAnalyticDef
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, h_step_46079⟩ := matrix_complex_ne_zero_of_compact_lem (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη h_step_41816 h_step_20085 => ?_⟩
  have hq : ∀ t, aux_sym_1413 (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      aux_sym_1413 (Matrix.of (c (X t))) (η t) := fun t => matrix_eq_of_complex_lem_4 _ _
  simpa only [hq] using h_step_46079 X η z hX hη h_step_41816 h_step_20085

end aux_sym_5167.AuxNs5459
