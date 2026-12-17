import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.ComplexDerivNs20

open aux_sym_5167.AuxNs5459

variable {n : ℕ}

private lemma eq_of_complex_lem_619 (c : ℂ) (w : AuxStruct22 n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma eq_of_complex_lem_1058 (c : ℂ) (w : AuxStruct22 n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, eq_of_complex_lem_619 (I * c) w]
  simp

private lemma eq_of_complex_lem_515 (ℓ : AuxStruct22 n →L[ℝ] ℂ) (c : ℂ) (w : AuxStruct22 n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [eq_of_complex_lem_1058, eq_of_complex_lem_619 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma eq_of_complex_lem_364 (ℓ : AuxStruct22 n →L[ℝ] ℂ) (c : ℂ) (w : AuxStruct22 n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [eq_of_complex_lem_1058, eq_of_complex_lem_619 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma sum_of_complex_lem_16 (ℓ : AuxStruct22 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → AuxStruct22 n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => eq_of_complex_lem_515 ℓ (c k) (e k)

private lemma sum_of_complex_lem_19 (ℓ : AuxStruct22 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → AuxStruct22 n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => eq_of_complex_lem_364 ℓ (c k) (e k)

private lemma sum_eq_of_complex_lem_57 (f : AuxStruct22 n → ℂ) (y : AuxStruct22 n) (c : Fin n → ℂ) (e : Fin n → AuxStruct22 n) :
    aux_sym_1609 f y (∑ k, c k • e k) = ∑ k, conj (c k) * aux_sym_1609 f y (e k) :=
  sum_of_complex_lem_19 (fderiv ℝ f y) c e

private lemma complex_deriv_lem_76 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : AuxStruct22 n) :
    fderiv ℝ (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have h_step_55675 : (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [aux_sym_310, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [h_step_55675, hh.fderiv]
  simp
  ring

private lemma complex_deriv_lem_35 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [aux_sym_1609]
  rw [complex_deriv_lem_76 hφ, complex_deriv_lem_76 hφ]

private lemma complex_eq_lem_736 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : AuxStruct22 n) :
    (aux_sym_3547 φ y a : ℂ) = aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z a) y a := by
  rw [complex_deriv_lem_35 hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [aux_sym_3547]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma complex_sum_lem_8 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : AuxStruct22 n) (c : Fin n → ℂ)
    (e : Fin n → AuxStruct22 n) :
    aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [complex_deriv_lem_35 hφ]
  have h1 := sum_of_complex_lem_16 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := sum_of_complex_lem_16 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem complex_sum_eq_lem_90 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : AuxStruct22 n) :
    (aux_sym_3547 φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (aux_decl_1015 k)) y (aux_decl_1015 j) := by
  have ha : a = ∑ j, a j • aux_decl_1015 j := by
    ext i
    simp [aux_decl_1015, Pi.single_apply]
  rw [complex_eq_lem_736 hφ]
  conv_lhs => rw [ha]
  rw [sum_eq_of_complex_lem_57]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [complex_sum_lem_8 hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end aux_sym_5167.AuxNs5459.ComplexDerivNs20
