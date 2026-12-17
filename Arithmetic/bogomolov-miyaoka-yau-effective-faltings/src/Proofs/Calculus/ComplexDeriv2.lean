import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.ComplexDerivNs16

open aux_sym_5167.AuxNs5459

variable {n : ℕ}

private lemma deriv_of_complex_lem_20 {B : AuxStruct22 n → ℂ} (hB : ContDiff ℝ ∞ B) (w : AuxStruct22 n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma deriv_eq_of_complex_lem_2 {B : AuxStruct22 n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : AuxStruct22 n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma deriv_eq_of_complex_lem_15 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : AuxStruct22 n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma deriv_eq_of_complex_lem_5 {f g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : AuxStruct22 n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma deriv_of_complex_lem_50 {B : AuxStruct22 n → ℂ} (hB : ContDiff ℝ ∞ B) (u : AuxStruct22 n) :
    Differentiable ℝ (fun z => aux_sym_310 B z u) := by
  have h1 := deriv_of_complex_lem_20 hB u
  have h2 := deriv_of_complex_lem_20 hB (I • u)
  unfold aux_sym_310
  fun_prop

private lemma deriv_of_complex_lem_31 {B : AuxStruct22 n → ℂ} (hB : ContDiff ℝ ∞ B) (v : AuxStruct22 n) :
    Differentiable ℝ (fun z => aux_sym_1609 B z v) := by
  have h1 := deriv_of_complex_lem_20 hB v
  have h2 := deriv_of_complex_lem_20 hB (I • v)
  unfold aux_sym_1609
  fun_prop

theorem aux_eq_lem_8839 {B : AuxStruct22 n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_310 B z u) y v = aux_sym_310 (fun z => aux_sym_1609 B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := deriv_of_complex_lem_20 hB u y
  have h2 := deriv_of_complex_lem_20 hB (I • u) y
  have h3 := deriv_of_complex_lem_20 hB v y
  have h4 := deriv_of_complex_lem_20 hB (I • v) y
  simp only [aux_sym_1609, aux_sym_310]
  rw [deriv_eq_of_complex_lem_5 h1 h2, deriv_eq_of_complex_lem_5 h1 h2, deriv_eq_of_complex_lem_15 h3 h4, deriv_eq_of_complex_lem_15 h3 h4]
  simp only [deriv_eq_of_complex_lem_2 hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem of_complex_lem_856 {P B : AuxStruct22 n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_310 B z u - aux_sym_310 P z u * B z) y v =
      aux_sym_310 (fun z => aux_sym_1609 B z v) y u - aux_sym_310 P y u * aux_sym_1609 B y v - aux_sym_1609 (fun z => aux_sym_310 P z u) y v * B y := by
  have h_step_53770 := deriv_of_complex_lem_50 hB u y
  have h_step_32599 := deriv_of_complex_lem_50 hP u y
  have h_step_14542 := (hB.differentiable (by simp)) y
  rw [← aux_eq_lem_8839 hB]
  unfold aux_sym_1609
  have h : HasFDerivAt (fun z => aux_sym_310 B z u - aux_sym_310 P z u * B z) _ y :=
    h_step_53770.hasFDerivAt.sub (h_step_32599.hasFDerivAt.mul h_step_14542.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem complex_lem_346 {φ : AuxStruct22 n → ℝ} {B : AuxStruct22 n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_310 B z u - aux_sym_310 (fun x => (φ x : ℂ)) z u * B z) y v =
      aux_sym_310 (fun z => aux_sym_1609 B z v) y u - aux_sym_310 (fun x => (φ x : ℂ)) y u * aux_sym_1609 B y v -
        aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z u) y v * B y :=
  of_complex_lem_856 (ofRealCLM.contDiff.comp hφ) hB y u v

end aux_sym_5167.AuxNs5459.ComplexDerivNs16
