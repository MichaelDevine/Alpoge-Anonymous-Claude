import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1762ExpIntegralEq
import Proofs.CoreArithmetic.CoreArithmeticNs2610DiffDerivEq
import Proofs.CoreArithmetic.CoreArithmeticNs3584CoreArithmeticEq

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open Arithmetic2.Hyperbolic.ConvexMeasureNs1762 Arithmetic2.Hyperbolic.CoreArithmeticNs2610 Arithmetic2.Hyperbolic.CoreArithmeticNs3584

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private theorem convex_measure_eq_lem_7120 {g : Space2 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space2 n) :
    ContDiff ℝ ∞ (fun z => derivDef_8 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold derivDef_8
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem convex_measure_eq_lem_4580 {g : Space2 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space2 n) :
    ContDiff ℝ ∞ (fun z => derivDef_32 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold derivDef_32
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem deriv_eq_zero_of_supp_lem_2 {g : Space2 n → ℂ} {y : Space2 n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem convex_measure_eq_zero_of_supp_lem_10 {g : Space2 n → ℂ} {y : Space2 n} (hy : y ∉ tsupport g) (u : Space2 n) :
    derivDef_8 g y u = 0 := by
  simp [derivDef_8, deriv_eq_zero_of_supp_lem_2 hy]

private theorem convex_measure_eq_zero_of_supp_lem_8 {g : Space2 n → ℂ} {y : Space2 n} (hy : y ∉ tsupport g) (u : Space2 n) :
    derivDef_32 g y u = 0 := by
  simp [derivDef_32, deriv_eq_zero_of_supp_lem_2 hy]

private theorem convex_measure_eq_lem_2270 {g : Space2 n → ℂ} (hg : HasCompactSupport g) (u : Space2 n) :
    HasCompactSupport (fun z => derivDef_32 g z u) :=
  HasCompactSupport.intro hg fun _ hy => convex_measure_eq_zero_of_supp_lem_8 hy u

private theorem integrable_prop_of_cont_compact_lem_2 {f : Space2 n → ℂ} {K : Set (Space2 n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

private theorem exp_integral_eq_lem_4 {φ : Space2 n → ℝ} {A B : Space2 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_step_hyp_34548 : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : Space2 n) :
    ∫ y, (derivDef_8 A y u - derivDef_8 (fun z => (φ z : ℂ)) y u * A y) *
        conj (derivDef_8 B y v - derivDef_8 (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, derivDef_32 A y v * conj (derivDef_32 B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => derivDef_8 B z v - derivDef_8 (fun x => (φ x : ℂ)) z v * B z) :=
    (convex_measure_eq_lem_7120 hB v).sub ((convex_measure_eq_lem_7120 hφc v).mul hB)
  have hC := convex_measure_eq_lem_4580 hB u
  have h_ne_zero_hyp_1368 := hA.continuous
  have hB0 := hB.continuous
  have val_fld_5594 := hC.continuous
  have val_fld_5610 := (convex_measure_eq_lem_7120 hC v).continuous
  have hQ := (convex_measure_eq_lem_4580 (convex_measure_eq_lem_7120 hφc v) u).continuous
  have hP := (convex_measure_eq_lem_7120 hφc v).continuous
  have hD := (convex_measure_eq_lem_4580 hA v).continuous
  rw [exp_integral_eq_lem_14 hφ hA h_step_hyp_34548 hG u]
  have h3 := exp_integral_eq_lem_14 hφ hC (convex_measure_eq_lem_2270 hBc u) hA v
  have key : ∀ y, A y * conj (derivDef_32 (fun z => derivDef_8 B z v - derivDef_8 (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((derivDef_8 (fun z => derivDef_32 B z u) y v - derivDef_8 (fun x => (φ x : ℂ)) y v * derivDef_32 B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [core_arithmetic_eq_lem_22540 hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have core_arithmetic_le_lem_4728 : Integrable fun y => conj ((derivDef_8 (fun z => derivDef_32 B z u) y v - derivDef_8 (fun x => (φ x : ℂ)) y v *
      derivDef_32 B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrable_prop_of_cont_compact_lem_2 h_step_hyp_34548 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have core_arithmetic_le_lem_2850 : Integrable fun y => A y * conj (B y) *
      conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrable_prop_of_cont_compact_lem_2 h_step_hyp_34548 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (derivDef_32 B y u * conj (derivDef_32 A y v) * (Real.exp (-φ y) : ℂ)) =
      derivDef_32 A y v * conj (derivDef_32 B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem sum_integral_eq_of_integrable_lem {f : Fin n → Fin n → Space2 n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem norm_sum_eq_lem_4 (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem sum_eq_lem_1848 {φ : Space2 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space2 n) :
    (derivDef_60 φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j)) := by
  have h := congrArg conj (sum_eq_lem_2624 hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem convex_measure_eq_lem_830 : IsExpNormSumLePred := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have matrix_linear_mem_lem_1776 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, derivDef_8 (α j) y u = 0 := fun y hy j => convex_measure_eq_zero_of_supp_lem_10 (h0 y hy j)
  have matrix_linear_ne_zero_lem_38 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, derivDef_32 (α j) y u = 0 := fun y hy j => convex_measure_eq_zero_of_supp_lem_8 (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => derivDef_8 (α j) y u := fun j u => (convex_measure_eq_lem_7120 (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => derivDef_32 (α j) y u := fun j u => (convex_measure_eq_lem_4580 (hs j) u).continuous
  have matrix_linear_eq_lem_12938 : ∀ u, Continuous fun y => derivDef_8 (fun z => (φ z : ℂ)) y u := fun u => (convex_measure_eq_lem_7120 hφc u).continuous
  have combinatoricsGraphDef_634 : ∀ u v, Continuous fun y => derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (convex_measure_eq_lem_4580 (convex_measure_eq_lem_7120 hφc u) v).continuous
  have coreArithmeticDef_1054 : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have integrable_prop_of_cont_compact_lem : ∀ f : Space2 n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrable_prop_of_cont_compact_lem_2 hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖derivDef_32 (α k) y (convexMeasureDef_898 j) - derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, derivDef_60 φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖derivDef_32 (α k) y (convexMeasureDef_898 j) - derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * conj (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α j) y (convexMeasureDef_898 k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := norm_sum_eq_lem_4 (fun j k => derivDef_32 (α j) y (convexMeasureDef_898 k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have matrix_linear_eq_lem_1198 : ∀ y, (((∑ j, ∑ k, ‖derivDef_32 (α j) y (convexMeasureDef_898 k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α j) y (convexMeasureDef_898 k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have contDef_4 : ∀ y, ((derivDef_60 φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, sum_eq_lem_1848 hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, matrix_linear_eq_lem_1198, contDef_4]
  have h_step_hyp_49034 : Integrable fun y => (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * conj (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [z0 y hy, matrix_linear_mem_lem_1776 y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α j) y (convexMeasureDef_898 k))) * (Real.exp (-φ y) : ℂ) :=
    integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [matrix_linear_ne_zero_lem_38 y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j))) * (Real.exp (-φ y) : ℂ) :=
    integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [matrix_linear_ne_zero_lem_38 y hy]
  have h_integrable_hyp_14 : Integrable fun y => (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * conj (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α j) y (convexMeasureDef_898 k))) * (Real.exp (-φ y) : ℂ) := h_step_hyp_49034.add iN
  rw [integral_sub h_integrable_hyp_14 iM, integral_add h_step_hyp_49034 iN]
  have tensorLiouvilleDef_188 : ∀ j k, Integrable fun y => (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y) * conj (derivDef_8 (α k) y (convexMeasureDef_898 k) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [z0 y hy, matrix_linear_mem_lem_1776 y hy]
  have core_arithmetic_le_lem_4728 : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have core_arithmetic_le_lem_2850 : ∀ j k, Integrable fun y => derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_prop_of_cont_compact_lem _ (by fun_prop) fun y hy => by simp [matrix_linear_ne_zero_lem_38 y hy]
  have e1 : ∀ y, (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * conj (∑ j, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y) * conj (derivDef_8 (α k) y (convexMeasureDef_898 k) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [sum_integral_eq_of_integrable_lem tensorLiouvilleDef_188, sum_integral_eq_of_integrable_lem core_arithmetic_le_lem_4728, sum_integral_eq_of_integrable_lem core_arithmetic_le_lem_2850]
  have hp : ∀ j k, ∫ y, (derivDef_8 (α j) y (convexMeasureDef_898 j) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 j) * α j y) * conj (derivDef_8 (α k) y (convexMeasureDef_898 k) - derivDef_8 (fun z => (φ z : ℂ)) y (convexMeasureDef_898 k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (derivDef_32 (fun z => derivDef_8 (fun x => (φ x : ℂ)) z (convexMeasureDef_898 k)) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, derivDef_32 (α j) y (convexMeasureDef_898 k) * conj (derivDef_32 (α k) y (convexMeasureDef_898 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => exp_integral_eq_lem_4 hφ (hs j) (hc j) (hs k) (hc k) (convexMeasureDef_898 j) (convexMeasureDef_898 k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end Arithmetic2.Hyperbolic
