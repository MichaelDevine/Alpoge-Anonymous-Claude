import Mathlib
import Proofs.CoreArithmetic.KBasicAbelianHeightsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs820

section h_step_hyp_41598
variable {C : CoreArithmeticNs812 ℂ}

theorem matrix_linear_prop_lem_10 (hC : Smooth2 C) {d : ℕ} {f : ℂ → ℝ} (hf : MatrixLinearNs2040 C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem diff_prop_lem_34 (hC : Smooth2 C) {d : ℕ} {f : ℂ → ℝ} (hf : MatrixLinearNs2040 C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((matrix_linear_prop_lem_10 hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem matrixDef_10 {α : ℕ} (hC : Smooth2 C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, MatrixLinearNs2040 C α (fun x => fderiv ℝ g x (contDef_64 x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : MatrixLinearNs2040 C d f) (e : ℂ) : MatrixLinearNs2040 C (d + α) (fun x => fderiv ℝ f x (contDef_64 x e)) := by
  induction hf with
  | const c => exact sum_eq_lem_4 (fun x => by simp) (IsAbelianHeightsLePred24 _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (diff_prop_lem_34 hC h1 hx) (diff_prop_lem_34 hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (diff_prop_lem_34 hC h1 hx) (diff_prop_lem_34 hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end h_step_hyp_41598

def WittSubspaceNs304 (D : CoreArithmeticNs812 ℂ) : Prop :=
  ∃ (sumDef_200 lam h_step_hyp_60558 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsCoreArithmeticEqPred2632 D 2 sumDef_200 ∧ IsCoreArithmeticEqPred2632 D 2 lam ∧ IsCoreArithmeticEqPred2632 D 2 h_step_hyp_60558 ∧
    DifferentiableOn ℂ sumDef_200 D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, MatrixLinearNs2040 D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_step_hyp_60558 z = 1 ∧ ‖(core_arithmetic_le_lem_14 z - sumDef_200 z) * h_step_hyp_60558 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * coreArithmeticDef_2286 z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * coreArithmeticDef_2286 w * (core_arithmetic_le_lem_14 w - sumDef_200 w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem deriv_ne_zero_of_has_deriv_lem {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [deriv_eq_of_has_deriv_lem h, deriv_eq_of_has_deriv_lem_10 h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem abelian_heights_le_lem (h0 : ConvexMeasureNs1902) (hd : DerivStruct2) {D : CoreArithmeticNs812 ℂ} {n : ℕ} (hD : CoreArithmeticNs228 D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (absDef_232 : MatrixLinearNs2040 D 2 h) (suppCoeffSumDef_2 : MatrixLinearNs2040 D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (sum_exists_lem_68 : ∀ z, 0 ≤ nn z)
    (matrix_linear_exists_lem_198 : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : WittSubspaceNs304 D) :
    ∃ D', CoreArithmeticNs3006 D' ∧ D'.U = D.U := by
  let D' : CoreArithmeticNs812 ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, MatrixLinearNs2040 D d f → MatrixLinearNs2040 D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, MatrixLinearNs2040 (coreArithmeticDef_2084 D.U) d f → MatrixLinearNs2040 D' d f :=
    fun hf => u (up (C := coreArithmeticDef_2084 D.U) (D := D) subset_rfl hD.gen hf)
  have gi : MatrixLinearNs2040 D' 1 (fun z => (h z)⁻¹) := MatrixLinearNs2040.gen (mem_insert _ _)
  have matrix_linear_le_lem_2338 : Smooth2 D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (matrix_linear_prop_lem_10 hD.smooth absDef_232).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have mkPlacedTensor := diff_on_diff_ne_zero_lem
  refine ⟨D', ⟨hD.sub, ?_, ⟨matrix_linear_le_lem_2338, ?_, ?_, ?_, ?_⟩, fun l => u0 (core_arithmetic_eq_lem_192 _ l), fun l => u0 (core_arithmetic_ne_zero_lem_70 _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h absDef_232 fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 matrix_linear_le_lem_2338 b).1 100 (by omega)
  · intro z hz
    have : (coreArithmeticDef_1614 * coreArithmeticDef_2286 z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero mkPlacedTensor (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (matrixDef_10 hD.smooth hD.fr absDef_232 e)
      refine (((matrix_det_eq_zero_lem_2 (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (diff_prop_lem_34 hD.smooth absDef_232 hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u suppCoeffSumDef_2).add (gi.mono (by norm_num))).mono (by norm_num), ?_, matrix_linear_exists_lem_198⟩
    exact fun z hz => add_nonneg (sum_exists_lem_68 z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, matrix_linear_prop_of_submodule_lem_68, -, -, e2, matrix_linear_eq_lem_9940, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (coreArithmeticDef_2084 D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : coreArithmeticDef_2204 z = 0
    · have linear_recurrence_eq_lem_500 : coreArithmeticDef_14 z ≠ 0 := by
        intro linear_recurrence_eq_lem_500
        rw [k, linear_recurrence_eq_lem_500] at matrix_linear_prop_of_submodule_lem_68
        norm_num at matrix_linear_prop_of_submodule_lem_68
      rcases deriv_ne_zero_of_has_deriv_lem matrix_linear_eq_lem_9940 (by simp [mkPlacedTensor, s0, linear_recurrence_eq_lem_500]) hζ with a | a
      exacts [⟨_, mem _ (by simp [coreArithmeticDef_2084]), a⟩, ⟨_, mem _ (by simp [coreArithmeticDef_2084]), a⟩]
    · rcases deriv_ne_zero_of_has_deriv_lem e2 (by simp [mkPlacedTensor, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [coreArithmeticDef_2084]), a⟩, ⟨_, mem _ (by simp [coreArithmeticDef_2084]), a⟩]
  · obtain ⟨sumDef_200, lam, h_step_hyp_60558, a, g, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := ex
    exact ⟨sumDef_200, lam, h_step_hyp_60558, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056,
      fun i => u (polynomial_rings_exists_lem_148 i), a7⟩

theorem matrix_linear_exists_lem_198 {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (h_eq_hyp_3968 : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (IsMvpolyPolyCardExistsPred10 : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((IsMvpolyPolyCardExistsPred10 R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨h_eq_hyp_3968 a, b.le⟩, h_eq_hyp_3968 a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨h_eq_hyp_3968 a, by linarith [inv_pos.2 b]⟩

theorem val_lt_lem_294 {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem exp_norm_eq_lem_42 (z : ℂ) : ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [PolynomialRingsNs360.complexAnalyticDef_42, Complex.norm_exp]
  simp

theorem norm_le_lem_604 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem norm_le_lem_690 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem norm_le_lem_482 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem norm_le_lem_622 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end CoreArithmeticNs820

end

end MatrixLinearNs610.K
