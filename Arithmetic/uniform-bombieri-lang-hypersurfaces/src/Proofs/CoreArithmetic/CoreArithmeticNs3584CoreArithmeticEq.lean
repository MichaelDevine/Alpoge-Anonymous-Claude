import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs3584

open Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma core_arithmetic_eq_lem_14828 (c : ℂ) (w : Space2 n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma core_arithmetic_eq_lem_24430 (c : ℂ) (w : Space2 n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, core_arithmetic_eq_lem_14828 (I * c) w]
  simp

private lemma core_arithmetic_eq_lem_12192 (ℓ : Space2 n →L[ℝ] ℂ) (c : ℂ) (w : Space2 n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [core_arithmetic_eq_lem_24430, core_arithmetic_eq_lem_14828 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma core_arithmetic_eq_lem_8804 (ℓ : Space2 n →L[ℝ] ℂ) (c : ℂ) (w : Space2 n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [core_arithmetic_eq_lem_24430, core_arithmetic_eq_lem_14828 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma sum_eq_lem_1200 (ℓ : Space2 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space2 n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => core_arithmetic_eq_lem_12192 ℓ (c k) (e k)

private lemma sum_eq_lem_1288 (ℓ : Space2 n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space2 n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => core_arithmetic_eq_lem_8804 ℓ (c k) (e k)

private lemma sum_eq_lem_1378 (f : Space2 n → ℂ) (y : Space2 n) (c : Fin n → ℂ) (e : Fin n → Space2 n) :
    derivDef_32 f y (∑ k, c k • e k) = ∑ k, conj (c k) * derivDef_32 f y (e k) :=
  sum_eq_lem_1288 (fderiv ℝ f y) c e

private lemma deriv_eq_lem_362 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space2 n) :
    fderiv ℝ (fun z => derivDef_8 (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have h_eq_hyp_9734 : (fun z => derivDef_8 (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [derivDef_8, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [h_eq_hyp_9734, hh.fderiv]
  simp
  ring

private lemma deriv_eq_lem_150 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space2 n) :
    derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [derivDef_32]
  rw [deriv_eq_lem_362 hφ, deriv_eq_lem_362 hφ]

private lemma core_arithmetic_eq_lem_25152 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space2 n) :
    (derivDef_60 φ y a : ℂ) = derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z a) y a := by
  rw [deriv_eq_lem_150 hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [derivDef_60]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma sum_eq_lem_352 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : Space2 n) (c : Fin n → ℂ)
    (e : Fin n → Space2 n) :
    derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [deriv_eq_lem_150 hφ]
  have h1 := sum_eq_lem_1200 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := sum_eq_lem_1200 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum_eq_lem_2624 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space2 n) :
    (derivDef_60 φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j) := by
  have ha : a = ∑ j, a j • convexMeasureDef_898 j := by
    ext i
    simp [convexMeasureDef_898, Pi.single_apply]
  rw [core_arithmetic_eq_lem_25152 hφ]
  conv_lhs => rw [ha]
  rw [sum_eq_lem_1378]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_eq_lem_352 hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Arithmetic2.Hyperbolic.CoreArithmeticNs3584
