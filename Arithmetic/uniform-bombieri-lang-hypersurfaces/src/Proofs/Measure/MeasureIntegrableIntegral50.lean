import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegrableIntegral32
import Proofs.Calculus.ComplexDeriv2
import Proofs.Calculus.ComplexDerivFinsetEq

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open aux_sym_5167.AuxNs5459.MeasureIntegrableNs41 aux_sym_5167.AuxNs5459.ComplexDerivNs16 aux_sym_5167.AuxNs5459.ComplexDerivNs20

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

private theorem of_complex_lem_885 {g : AuxStruct22 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : AuxStruct22 n) :
    ContDiff ℝ ∞ (fun z => aux_sym_310 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold aux_sym_310
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem of_complex_lem_557 {g : AuxStruct22 n → ℂ} (hg : ContDiff ℝ ∞ g) (u : AuxStruct22 n) :
    ContDiff ℝ ∞ (fun z => aux_sym_1609 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold aux_sym_1609
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem deriv_eq_zero_of_complex_lem_7 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem eq_zero_of_complex_lem_157 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ tsupport g) (u : AuxStruct22 n) :
    aux_sym_310 g y u = 0 := by
  simp [aux_sym_310, deriv_eq_zero_of_complex_lem_7 hy]

private theorem eq_zero_of_complex_lem_144 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (hy : y ∉ tsupport g) (u : AuxStruct22 n) :
    aux_sym_1609 g y u = 0 := by
  simp [aux_sym_1609, deriv_eq_zero_of_complex_lem_7 hy]

private theorem of_complex_lem_260 {g : AuxStruct22 n → ℂ} (hg : HasCompactSupport g) (u : AuxStruct22 n) :
    HasCompactSupport (fun z => aux_sym_1609 g z u) :=
  HasCompactSupport.intro hg fun _ hy => eq_zero_of_complex_lem_144 hy u

private theorem integrable_of_complex_continuous_lem_4 {f : AuxStruct22 n → ℂ} {K : Set (AuxStruct22 n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)

private theorem integral_complex_lem_8 {φ : AuxStruct22 n → ℝ} {A B : AuxStruct22 n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_step_30459 : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : AuxStruct22 n) :
    ∫ y, (aux_sym_310 A y u - aux_sym_310 (fun z => (φ z : ℂ)) y u * A y) *
        conj (aux_sym_310 B y v - aux_sym_310 (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, aux_sym_1609 A y v * conj (aux_sym_1609 B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => aux_sym_310 B z v - aux_sym_310 (fun x => (φ x : ℂ)) z v * B z) :=
    (of_complex_lem_885 hB v).sub ((of_complex_lem_885 hφc v).mul hB)
  have hC := of_complex_lem_557 hB u
  have h_step_37854 := hA.continuous
  have hB0 := hB.continuous
  have aux_sym_9176 := hC.continuous
  have aux_sym_9197 := (of_complex_lem_885 hC v).continuous
  have hQ := (of_complex_lem_557 (of_complex_lem_885 hφc v) u).continuous
  have hP := (of_complex_lem_885 hφc v).continuous
  have hD := (of_complex_lem_557 hA v).continuous
  rw [integral_complex_lem_19 hφ hA h_step_30459 hG u]
  have h3 := integral_complex_lem_19 hφ hC (of_complex_lem_260 hBc u) hA v
  have key : ∀ y, A y * conj (aux_sym_1609 (fun z => aux_sym_310 B z v - aux_sym_310 (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((aux_sym_310 (fun z => aux_sym_1609 B z u) y v - aux_sym_310 (fun x => (φ x : ℂ)) y v * aux_sym_1609 B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [complex_lem_346 hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have aux_sym_7635 : Integrable fun y => conj ((aux_sym_310 (fun z => aux_sym_1609 B z u) y v - aux_sym_310 (fun x => (φ x : ℂ)) y v *
      aux_sym_1609 B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrable_of_complex_continuous_lem_4 h_step_30459 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have aux_sym_4725 : Integrable fun y => A y * conj (B y) *
      conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrable_of_complex_continuous_lem_4 h_step_30459 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub aux_sym_7635 aux_sym_4725, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (aux_sym_1609 B y u * conj (aux_sym_1609 A y v) * (Real.exp (-φ y) : ℂ)) =
      aux_sym_1609 A y v * conj (aux_sym_1609 B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem integral_sum_eq_of_integrable_lem {f : Fin n → Fin n → AuxStruct22 n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem complex_norm_lem_3 (p : Fin n → Fin n → ℂ) :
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

private theorem complex_sum_eq_lem_61 {φ : AuxStruct22 n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : AuxStruct22 n) :
    (aux_sym_3547 φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (aux_decl_1015 k)) y (aux_decl_1015 j)) := by
  have h := congrArg conj (complex_sum_eq_lem_90 hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem aux_lem_3521 : integralComplexNormDef_6 := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have aux_sym_7014 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, aux_sym_310 (α j) y u = 0 := fun y hy j => eq_zero_of_complex_lem_157 (h0 y hy j)
  have aux_sym_619 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, aux_sym_1609 (α j) y u = 0 := fun y hy j => eq_zero_of_complex_lem_144 (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => aux_sym_310 (α j) y u := fun j u => (of_complex_lem_885 (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => aux_sym_1609 (α j) y u := fun j u => (of_complex_lem_557 (hs j) u).continuous
  have aux_sym_10146 : ∀ u, Continuous fun y => aux_sym_310 (fun z => (φ z : ℂ)) y u := fun u => (of_complex_lem_885 hφc u).continuous
  have aux_sym_10046 : ∀ u v, Continuous fun y => aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (of_complex_lem_557 (of_complex_lem_885 hφc u) v).continuous
  have aux_sym_3954 : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have aux_sym_1045 : ∀ f : AuxStruct22 n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrable_of_complex_continuous_lem_4 hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖aux_sym_1609 (α k) y (aux_decl_1015 j) - aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, aux_sym_3547 φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖aux_sym_1609 (α k) y (aux_decl_1015 j) - aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * conj (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α j) y (aux_decl_1015 k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := complex_norm_lem_3 (fun j k => aux_sym_1609 (α j) y (aux_decl_1015 k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have aux_sym_1137 : ∀ y, (((∑ j, ∑ k, ‖aux_sym_1609 (α j) y (aux_decl_1015 k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α j) y (aux_decl_1015 k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have aux_sym_1102 : ∀ y, ((aux_sym_3547 φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (aux_decl_1015 k)) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, complex_sum_eq_lem_61 hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, aux_sym_1137, aux_sym_1102]
  have h_step_43384 : Integrable fun y => (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * conj (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    aux_sym_1045 _ (by fun_prop) fun y hy => by simp [z0 y hy, aux_sym_7014 y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α j) y (aux_decl_1015 k))) * (Real.exp (-φ y) : ℂ) :=
    aux_sym_1045 _ (by fun_prop) fun y hy => by simp [aux_sym_619 y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j))) * (Real.exp (-φ y) : ℂ) :=
    aux_sym_1045 _ (by fun_prop) fun y hy => by simp [aux_sym_619 y hy]
  have h_step_6391 : Integrable fun y => (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * conj (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α j) y (aux_decl_1015 k))) * (Real.exp (-φ y) : ℂ) := h_step_43384.add iN
  rw [integral_sub h_step_6391 iM, integral_add h_step_43384 iN]
  have aux_sym_10537 : ∀ j k, Integrable fun y => (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y) * conj (aux_sym_310 (α k) y (aux_decl_1015 k) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => aux_sym_1045 _ (by fun_prop) fun y hy => by simp [z0 y hy, aux_sym_7014 y hy]
  have aux_sym_7635 : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (aux_decl_1015 k)) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => aux_sym_1045 _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have aux_sym_4725 : ∀ j k, Integrable fun y => aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => aux_sym_1045 _ (by fun_prop) fun y hy => by simp [aux_sym_619 y hy]
  have e1 : ∀ y, (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * conj (∑ j, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y) * conj (aux_sym_310 (α k) y (aux_decl_1015 k) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [integral_sum_eq_of_integrable_lem aux_sym_10537, integral_sum_eq_of_integrable_lem aux_sym_7635, integral_sum_eq_of_integrable_lem aux_sym_4725]
  have hp : ∀ j k, ∫ y, (aux_sym_310 (α j) y (aux_decl_1015 j) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 j) * α j y) * conj (aux_sym_310 (α k) y (aux_decl_1015 k) - aux_sym_310 (fun z => (φ z : ℂ)) y (aux_decl_1015 k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (aux_sym_1609 (fun z => aux_sym_310 (fun x => (φ x : ℂ)) z (aux_decl_1015 k)) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, aux_sym_1609 (α j) y (aux_decl_1015 k) * conj (aux_sym_1609 (α k) y (aux_decl_1015 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integral_complex_lem_8 hφ (hs j) (hc j) (hs k) (hc k) (aux_decl_1015 j) (aux_decl_1015 k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end aux_sym_5167.AuxNs5459
