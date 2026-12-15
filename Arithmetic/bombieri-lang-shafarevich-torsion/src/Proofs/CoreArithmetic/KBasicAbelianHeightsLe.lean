import Mathlib
import Proofs.CoreArithmetic.KCoreArithmeticNs812

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs820

section basic
variable {X : Type} {C : CoreArithmeticNs812 X}

theorem IsAbelianHeightsLePred24 (d : ℕ) (c : ℝ) : MatrixLinearNs2040 C d (fun _ => c) := (MatrixLinearNs2040.const c).mono (Nat.zero_le d)

theorem sum_eq_lem_4 {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 C d g :=
  hf.congr (fun x _ => h x)

theorem matrix_det_eq_zero_lem_2 {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 C d (fun x => c * f x) :=
  ((MatrixLinearNs2040.const c).mul hf).mono (by omega)

theorem core_arithmetic_prop_lem_12 {d : ℕ} {f g : X → ℝ} (hf : MatrixLinearNs2040 C d f) (hg : MatrixLinearNs2040 C d g) : MatrixLinearNs2040 C d (fun x => f x - g x) :=
  sum_eq_lem_4 (fun x => by ring) (hf.add (matrix_det_eq_zero_lem_2 (-1) hg))

theorem core_arithmetic_iff_lem_1048 {d : ℕ} {f : X → ℂ} :
    IsCoreArithmeticEqPred2632 C d f ↔ MatrixLinearNs2040 C d (fun x => (f x).re) ∧ MatrixLinearNs2040 C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine sum_eq_lem_4 (fun x => ?_) ((matrix_det_eq_zero_lem_2 (l 1) h.1).add (matrix_det_eq_zero_lem_2 (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem core_arithmetic_eq_lem_146 {d e : ℕ} {f g : X → ℂ} (hf : IsCoreArithmeticEqPred2632 C d f) (hg : IsCoreArithmeticEqPred2632 C e g) :
    IsCoreArithmeticEqPred2632 C (d + e) (fun x => f x * g x) := by
  rw [core_arithmetic_iff_lem_1048] at *
  exact ⟨sum_eq_lem_4 (fun x => Complex.mul_re _ _) (core_arithmetic_prop_lem_12 (hf.1.mul hg.1) (hf.2.mul hg.2)),
    sum_eq_lem_4 (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem core_arithmetic_eq_lem_9790 (d : ℕ) (c : ℂ) : IsCoreArithmeticEqPred2632 C d (fun _ => c) := fun l => IsAbelianHeightsLePred24 d (l c)

theorem core_arithmetic_eq_lem_25582 {d : ℕ} {f g : X → ℂ} (hf : IsCoreArithmeticEqPred2632 C d f) (hg : IsCoreArithmeticEqPred2632 C d g) :
    IsCoreArithmeticEqPred2632 C d (fun x => f x - g x) := fun l => sum_eq_lem_4 (fun x => by simp) (core_arithmetic_prop_lem_12 (hf l) (hg l))

theorem core_arithmetic_eq_lem_1006 {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : IsCoreArithmeticEqPred2632 C d f) : IsCoreArithmeticEqPred2632 C e f :=
  fun l => (hf l).mono h

theorem core_arithmetic_subset_lem_40 {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : IsCoreArithmeticEqPred2632 C d f) : IsCoreArithmeticEqPred2632 C d g :=
  fun l => sum_eq_lem_4 (fun x => by rw [h x]) (hf l)

theorem up {D : CoreArithmeticNs812 X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : MatrixLinearNs2040 C d f) :
    MatrixLinearNs2040 D d f := by
  induction hf with
  | const c => exact MatrixLinearNs2040.const c
  | gen hg => exact MatrixLinearNs2040.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem core_arithmetic_eq_lem_19688 {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    IsCoreArithmeticEqPred2632 (C.ext ℂ) 1 (fun p => f p.1) :=
  core_arithmetic_iff_lem_1048.2 ⟨MatrixLinearNs2040.gen (Or.inl ⟨_, h1, rfl⟩), MatrixLinearNs2040.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem has_deriv_eq_lem_24 : IsCoreArithmeticEqPred2632 (C.ext ℂ) 1 (fun p => p.2) := fun l => MatrixLinearNs2040.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem core_arithmetic_eq_of_has_deriv_lem_2 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem core_arithmetic_eq_of_has_deriv_lem {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem deriv_eq_of_has_deriv_lem {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(core_arithmetic_eq_of_has_deriv_lem_2 h).fderiv]; rfl

theorem deriv_eq_of_has_deriv_lem_10 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(core_arithmetic_eq_of_has_deriv_lem h).fderiv]; rfl

theorem norm_le_lem_258 : ‖coreArithmeticDef_1614‖ = 2 * Real.pi := by
  simp [coreArithmeticDef_1614, abs_of_pos Real.pi_pos]

theorem norm_le_lem_332 : 6 ≤ ‖coreArithmeticDef_1614‖ := by rw [norm_le_lem_258]; linarith [Real.pi_gt_three]

theorem norm_ne_zero_lem_22 : ‖coreArithmeticDef_1614‖ ≤ 7 := by rw [norm_le_lem_258]; linarith [Real.pi_lt_d2]

theorem diff_on_diff_ne_zero_lem : coreArithmeticDef_1614 ≠ 0 := norm_pos_iff.1 (by linarith [norm_le_lem_332])

theorem core_arithmetic_prop_of_diff_on_diff_lem_2 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem core_arithmetic_eq_of_diff_on_diff_lem {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (core_arithmetic_prop_of_diff_on_diff_lem_2 hU hf)

theorem core_arithmetic_eq_of_diff_on_diff_lem_4 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (core_arithmetic_prop_of_diff_on_diff_lem_2 hU hf)

theorem deriv_eq_of_has_deriv_lem_12 {D : CoreArithmeticNs812 ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, coreArithmeticDef_2286 z ≠ 0 ∧ HasDerivAt f (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * F z) z) (hF : IsCoreArithmeticEqPred2632 D α F) (e : ℂ) :
    MatrixLinearNs2040 D α (fun z => fderiv ℝ (fun w => (f w).re) z (contDef_64 z e)) ∧
      MatrixLinearNs2040 D α (fun z => fderiv ℝ (fun w => (f w).im) z (contDef_64 z e)) := by
  have h := core_arithmetic_iff_lem_1048.1 (core_arithmetic_eq_lem_146 hF (core_arithmetic_eq_lem_9790 0 e))
  have k : ∀ z ∈ D.U, coreArithmeticDef_1614 * coreArithmeticDef_2286 z * F z * contDef_64 z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := diff_on_diff_ne_zero_lem
    simp only [contDef_64, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [deriv_eq_of_has_deriv_lem (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [deriv_eq_of_has_deriv_lem_10 (hs z hz).2, k z hz]⟩

def coreArithmeticDef_2084 (U : Set ℂ) : CoreArithmeticNs812 ℂ :=
  ⟨U, {fun z => (coreArithmeticDef_2204 z).re, fun z => (coreArithmeticDef_2204 z).im, fun z => (coreArithmeticDef_14 z).re, fun z => (coreArithmeticDef_14 z).im}⟩

structure CoreArithmeticNs228 (D : CoreArithmeticNs812 ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ PolynomialRingsNs360.MatrixLinearNs4
  smooth : Smooth2 D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, MatrixLinearNs2040 D 3 (fun z => fderiv ℝ g z (contDef_64 z e))
  gen : (coreArithmeticDef_2084 D.U).G ⊆ D.G

theorem core_arithmetic_eq_lem_192 (U : Set ℂ) : IsCoreArithmeticEqPred2632 (coreArithmeticDef_2084 U) 1 coreArithmeticDef_14 :=
  core_arithmetic_iff_lem_1048.2 ⟨MatrixLinearNs2040.gen (by simp [coreArithmeticDef_2084]), MatrixLinearNs2040.gen (by simp [coreArithmeticDef_2084])⟩

theorem core_arithmetic_ne_zero_lem_70 (U : Set ℂ) : IsCoreArithmeticEqPred2632 (coreArithmeticDef_2084 U) 1 coreArithmeticDef_2204 :=
  core_arithmetic_iff_lem_1048.2 ⟨MatrixLinearNs2040.gen (by simp [coreArithmeticDef_2084]), MatrixLinearNs2040.gen (by simp [coreArithmeticDef_2084])⟩

theorem core_arithmetic_prop_lem_848 (h0 : ConvexMeasureNs1902) (hd : DerivStruct2) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ PolynomialRingsNs360.MatrixLinearNs4)
    (h : (InjOn coreArithmeticDef_14 U ∧ ∀ z ∈ U, coreArithmeticDef_2204 z ≠ 0) ∨ (InjOn coreArithmeticDef_2204 U ∧ ∀ z ∈ U, coreArithmeticDef_14 z ≠ 0)) : CoreArithmeticNs228 (coreArithmeticDef_2084 U) 5 := by
  have s0 : ∀ z ∈ U, coreArithmeticDef_2286 z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have matrix_linear_prop_of_submodule_lem_68 : ∀ z ∈ U, coreArithmeticDef_14 z ^ 3 - coreArithmeticDef_2204 z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt coreArithmeticDef_14 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have matrix_linear_eq_lem_9940 : ∀ z ∈ U, HasDerivAt coreArithmeticDef_2204 (coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_14 z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ coreArithmeticDef_14 U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ coreArithmeticDef_2204 U := fun z hz => (matrix_linear_eq_lem_9940 z hz).differentiableAt.differentiableWithinAt
  have mkPlacedTensor := diff_on_diff_ne_zero_lem
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [core_arithmetic_eq_of_diff_on_diff_lem hU d3, core_arithmetic_eq_of_diff_on_diff_lem_4 hU d3, core_arithmetic_eq_of_diff_on_diff_lem hU d2, core_arithmetic_eq_of_diff_on_diff_lem_4 hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have matrix_linear_eq_lem_4104 := hd.2.1 U coreArithmeticDef_14 hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [mkPlacedTensor, s0 z hz, hn z hz]
      have matrix_linear_le_lem_2338 : Smooth2 (⟨U, {fun z => (coreArithmeticDef_14 z).re, fun z => (coreArithmeticDef_14 z).im}⟩ : CoreArithmeticNs812 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [core_arithmetic_eq_of_diff_on_diff_lem hU d2, core_arithmetic_eq_of_diff_on_diff_lem_4 hU d2]⟩
      have x1 := core_arithmetic_eq_lem_19688 (C := ⟨U, {fun z => (coreArithmeticDef_14 z).re, fun z => (coreArithmeticDef_14 z).im}⟩) (f := coreArithmeticDef_14) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 matrix_linear_le_lem_2338 matrix_linear_eq_lem_4104).2.1 coreArithmeticDef_2204 (fun p => coreArithmeticDef_14 p.1 * coreArithmeticDef_14 p.1 * coreArithmeticDef_14 p.1 - p.2 * p.2 - 1728) (core_arithmetic_prop_of_diff_on_diff_lem_2 hU d3)
        (core_arithmetic_eq_lem_25582 (core_arithmetic_eq_lem_25582 (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_146 x1 x1) x1) (core_arithmetic_eq_lem_1006 (by norm_num) (core_arithmetic_eq_lem_146 has_deriv_eq_lem_24 has_deriv_eq_lem_24))) (core_arithmetic_eq_lem_9790 3 _))
        fun z hz => ⟨by linear_combination matrix_linear_prop_of_submodule_lem_68 z hz, -(1 * coreArithmeticDef_2204 z + coreArithmeticDef_2204 z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (coreArithmeticDef_2204 z)).fun_mul (hasDerivAt_id' (coreArithmeticDef_2204 z))).const_sub
            (coreArithmeticDef_14 z * coreArithmeticDef_14 z * coreArithmeticDef_14 z)).sub_const 1728⟩
    · have matrix_linear_eq_lem_4104 := hd.2.1 U coreArithmeticDef_2204 hU d3 hi fun z hz => by
        rw [(matrix_linear_eq_lem_9940 z hz).deriv]; simp [mkPlacedTensor, s0 z hz, hn z hz]
      have matrix_linear_le_lem_2338 : Smooth2 (⟨U, {fun z => (coreArithmeticDef_2204 z).re, fun z => (coreArithmeticDef_2204 z).im}⟩ : CoreArithmeticNs812 ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [core_arithmetic_eq_of_diff_on_diff_lem hU d3, core_arithmetic_eq_of_diff_on_diff_lem_4 hU d3]⟩
      have x1 := core_arithmetic_eq_lem_19688 (C := ⟨U, {fun z => (coreArithmeticDef_2204 z).re, fun z => (coreArithmeticDef_2204 z).im}⟩) (f := coreArithmeticDef_2204) (by simp) (by simp)
      have mvpoly_poly_eq_lem_1986 := (hd.2.2 _ 0 3 matrix_linear_le_lem_2338 matrix_linear_eq_lem_4104).2.1 coreArithmeticDef_14 (fun p => p.2 ^ 3 - coreArithmeticDef_2204 p.1 * coreArithmeticDef_2204 p.1 - 1728) (core_arithmetic_prop_of_diff_on_diff_lem_2 hU d2)
        (core_arithmetic_eq_lem_25582 (core_arithmetic_eq_lem_25582 (core_arithmetic_subset_lem_40 (fun p => by ring) (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_146 has_deriv_eq_lem_24 has_deriv_eq_lem_24) has_deriv_eq_lem_24))
          (core_arithmetic_eq_lem_1006 (by norm_num) (core_arithmetic_eq_lem_146 x1 x1))) (core_arithmetic_eq_lem_9790 3 _))
        fun z hz => ⟨by linear_combination matrix_linear_prop_of_submodule_lem_68 z hz, ((3 : ℕ) : ℂ) * coreArithmeticDef_14 z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (coreArithmeticDef_14 z)).sub_const (coreArithmeticDef_2204 z * coreArithmeticDef_2204 z)).sub_const 1728⟩
      have : coreArithmeticDef_2084 U = (⟨U, {fun z => (coreArithmeticDef_2204 z).re, fun z => (coreArithmeticDef_2204 z).im}⟩ : CoreArithmeticNs812 ℂ).matrix_linear_eventually_lem_2 coreArithmeticDef_14 := by
        simp only [coreArithmeticDef_2084, CoreArithmeticNs812.matrix_linear_eventually_lem_2]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact mvpoly_poly_eq_lem_1986
  · have a2 := deriv_eq_of_has_deriv_lem_12 (D := coreArithmeticDef_2084 U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (core_arithmetic_subset_lem_40 (fun z => by ring) (core_arithmetic_eq_lem_1006 (by norm_num) (core_arithmetic_eq_lem_146 (core_arithmetic_ne_zero_lem_70 U) (core_arithmetic_eq_lem_9790 0 (-1 / 3)))))
    have a3 := deriv_eq_of_has_deriv_lem_12 (D := coreArithmeticDef_2084 U) (α := 3) (fun z hz => ⟨s0 z hz, matrix_linear_eq_lem_9940 z hz⟩)
      (core_arithmetic_subset_lem_40 (fun z => by ring) (core_arithmetic_eq_lem_1006 (by norm_num) (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_192 U) (core_arithmetic_eq_lem_192 U)) (core_arithmetic_eq_lem_9790 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end CoreArithmeticNs820

end

end MatrixLinearNs610.K
