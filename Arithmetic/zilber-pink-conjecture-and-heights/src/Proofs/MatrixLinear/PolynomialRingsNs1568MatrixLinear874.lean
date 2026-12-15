import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal

set_option autoImplicit false

namespace PureShimura.PolynomialRingsNs1568

open Matrix

section
variable {e r : ℕ}

def matrixLinearDef_874 (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def matrixSumDef_32 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m) k') / z (matrixLinearDef_874 j m) j
    else m i k

theorem matrix_sum_eq_lem_94 (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem sum_eq_lem_2650 (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem matrix_linear_eq_lem_5162 (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    matrixLinearDef_874 j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [matrixLinearDef_874]

theorem matrix_linear_eq_of_matrix_lem_482 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (h_step_hyp_364 : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    matrixSumDef_32 z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [matrixSumDef_32, matrix_linear_eq_lem_5162]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [matrix_sum_eq_lem_94, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, sum_eq_lem_2650 (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self h_step_hyp_364, mul_one]
  · simp [hk]

theorem sum_eq_lem_1750 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    matrixSumDef_32 z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m + t • ξ) k') /
        z (matrixLinearDef_874 j m + t • ξ) j else m i k := by
  have hcol : matrixLinearDef_874 j (m + t • fun i k => if k = j then ξ i else 0) = matrixLinearDef_874 j m + t • ξ := by
    funext i; simp [matrixLinearDef_874]
  funext i k
  simp only [matrixSumDef_32, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem diff_prop_of_diff_on_lem_4 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_hyp_61992 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (core_arithmetic_eq_lem_15176 : matrixLinearDef_874 j m ∈ Ω)
    (h_step_hyp_364 : z (matrixLinearDef_874 j m) j ≠ 0) : DifferentiableAt ℂ (matrixSumDef_32 z j) m := by
  have hcol : DifferentiableAt ℂ (matrixLinearDef_874 (e := e) j) m := by
    unfold matrixLinearDef_874; fun_prop
  have deriv_card_coeff_prop_lem : DifferentiableAt ℂ (fun m => z (matrixLinearDef_874 j m)) m :=
    (hz.differentiableAt (h_step_hyp_61992.mem_nhds core_arithmetic_eq_lem_15176)).comp m hcol
  have matrix_linear_eq_lem_8390 : ∀ k', DifferentiableAt ℂ (fun m => z (matrixLinearDef_874 j m) k') m :=
    fun k' => differentiableAt_pi.mp deriv_card_coeff_prop_lem k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [matrixSumDef_32, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (matrix_linear_eq_lem_8390 k')
    exact hs.neg.mul ((matrix_linear_eq_lem_8390 j).inv h_step_hyp_364)
  · simp only [matrixSumDef_32, hk, if_false]
    fun_prop

theorem has_deriv_eq_of_diff_on_diff_lem (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_hyp_61992 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (core_arithmetic_eq_lem_15176 : matrixLinearDef_874 j m ∈ Ω) (h_step_hyp_364 : z (matrixLinearDef_874 j m) j ≠ 0)
    (det_exists_lem_30 : Matrix.of (matrixSumDef_32 z j m) *ᵥ fderiv ℂ z (matrixLinearDef_874 j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => matrixSumDef_32 z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have h_diff_hyp_86 : HasFDerivAt z (fderiv ℂ z (matrixLinearDef_874 j m)) (matrixLinearDef_874 j m) :=
    (hz.differentiableAt (h_step_hyp_61992.mem_nhds core_arithmetic_eq_lem_15176)).hasFDerivAt
  have h_step_hyp_45128 : HasDerivAt (fun t : ℂ => matrixLinearDef_874 j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (matrixLinearDef_874 j m)
  have IsConvexMeasureExistsPred82 : HasDerivAt (fun t : ℂ => z (matrixLinearDef_874 j m + t • ξ)) (fderiv ℂ z (matrixLinearDef_874 j m) ξ) 0 :=
    h_diff_hyp_86.comp_hasDerivAt_of_eq 0 h_step_hyp_45128 (by simp)
  have h_lt_hyp_1880 : ∀ k', HasDerivAt (fun t : ℂ => z (matrixLinearDef_874 j m + t • ξ) k') (fderiv ℂ z (matrixLinearDef_874 j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp IsConvexMeasureExistsPred82 k'
  rw [funext (sum_eq_lem_1750 z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (matrixLinearDef_874 j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (h_lt_hyp_1880 k').const_mul _)
    have h_step_hyp_21172 : z (matrixLinearDef_874 j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using h_step_hyp_364
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m + t • ξ) k')
      (d := fun t : ℂ => z (matrixLinearDef_874 j m + t • ξ) j) hN.neg (h_lt_hyp_1880 j) h_step_hyp_21172
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun det_exists_lem_30 i
    rw [matrix_sum_eq_lem_94, Pi.zero_apply] at h1
    have h2 : ∀ k', matrixSumDef_32 z j m i k' * fderiv ℂ z (matrixLinearDef_874 j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (matrixLinearDef_874 j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m) k') /
          z (matrixLinearDef_874 j m) j * fderiv ℂ z (matrixLinearDef_874 j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [matrixSumDef_32]
      · simp [matrixSumDef_32, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m) k') / z (matrixLinearDef_874 j m) j *
        fderiv ℂ z (matrixLinearDef_874 j m) ξ j * z (matrixLinearDef_874 j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (matrixLinearDef_874 j m) k') * fderiv ℂ z (matrixLinearDef_874 j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h_step_hyp_364]
    linear_combination (-z (matrixLinearDef_874 j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem deriv_eq_zero_of_diff_on_diff_lem_4 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_hyp_61992 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (core_arithmetic_eq_lem_15176 : matrixLinearDef_874 j m ∈ Ω) (h_step_hyp_364 : z (matrixLinearDef_874 j m) j ≠ 0)
    (det_exists_lem_30 : Matrix.of (matrixSumDef_32 z j m) *ᵥ fderiv ℂ z (matrixLinearDef_874 j m) ξ = 0) :
    fderiv ℂ (matrixSumDef_32 z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => matrixSumDef_32 z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (matrixSumDef_32 z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (diff_prop_of_diff_on_lem_4 z Ω h_step_hyp_61992 hz j m core_arithmetic_eq_lem_15176 h_step_hyp_364).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (has_deriv_eq_of_diff_on_diff_lem z Ω h_step_hyp_61992 hz j m ξ core_arithmetic_eq_lem_15176 h_step_hyp_364 det_exists_lem_30)

end

theorem matrix_linear_eq_lem_1680 : IsDiffOnDiffDerivNeZeroPred := by
  intro e r Ω z h_step_hyp_61992 hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | matrixLinearDef_874 j m ∈ Ω ∧ z (matrixLinearDef_874 j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (matrixSumDef_32 z j m) *ᵥ fderiv ℂ z (matrixLinearDef_874 j m) ξ = 0}
  have h_step_hyp_34084 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (matrixSumDef_32 z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (matrixSumDef_32 z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((diff_prop_of_diff_on_lem_4 z Ω h_step_hyp_61992 hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨core_arithmetic_eq_lem_15176, h_step_hyp_364, ξ, hξ, det_exists_lem_30⟩ := hm
      show LinearMap.det ((fderiv ℂ (matrixSumDef_32 z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact deriv_eq_zero_of_diff_on_diff_lem_4 z Ω h_step_hyp_61992 hz j m ξ core_arithmetic_eq_lem_15176 h_step_hyp_364 det_exists_lem_30
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, matrixSumDef_32 z j '' S j) = 0 := MeasureTheory.measure_iUnion_null h_step_hyp_34084
  have hD : Dense (⋃ j, matrixSumDef_32 z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v core_arithmetic_eq_lem_15176 witt_subspace_prop_lem_538 hcz ξ hξ
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact witt_subspace_prop_lem_538 (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, coeff_ne_zero_of_val_lem, ?_⟩,
    matrix_linear_eq_of_matrix_lem_482 z j c v hj hcz⟩)
  · rw [matrix_linear_eq_lem_5162]; exact core_arithmetic_eq_lem_15176
  · rw [matrix_linear_eq_lem_5162]; exact hj
  · rw [matrix_linear_eq_of_matrix_lem_482 z j c v hj hcz, matrix_linear_eq_lem_5162]; exact hξ

end PureShimura.PolynomialRingsNs1568
