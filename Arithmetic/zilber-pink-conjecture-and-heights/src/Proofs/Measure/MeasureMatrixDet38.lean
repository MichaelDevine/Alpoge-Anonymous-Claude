import Mathlib
import Proofs.Convex.ConvexDerivationMvpoly

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_7188

open Matrix

section
variable {e r : ℕ}

def complexDef_357 (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def complexSumDef_65 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m) k') / z (complexDef_357 j m) j
    else m i k

theorem matrix_sum_eq_of_complex_lem_2 (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem complex_sum_eq_lem_92 (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem eq_of_complex_lem_399 (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    complexDef_357 j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [complexDef_357]

theorem eq_of_matrix_complex_lem_107 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (h_step_281 : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    complexSumDef_65 z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [complexSumDef_65, eq_of_complex_lem_399]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [matrix_sum_eq_of_complex_lem_2, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, complex_sum_eq_lem_92 (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self h_step_281, mul_one]
  · simp [hk]

theorem complex_sum_eq_lem_57 (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    complexSumDef_65 z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m + t • ξ) k') /
        z (complexDef_357 j m + t • ξ) j else m i k := by
  have hcol : complexDef_357 j (m + t • fun i k => if k = j then ξ i else 0) = complexDef_357 j m + t • ξ := by
    funext i; simp [complexDef_357]
  funext i k
  simp only [complexSumDef_65, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem complex_deriv_lem_72 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_54887 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (aux_sym_6589 : complexDef_357 j m ∈ Ω)
    (h_step_281 : z (complexDef_357 j m) j ≠ 0) : DifferentiableAt ℂ (complexSumDef_65 z j) m := by
  have hcol : DifferentiableAt ℂ (complexDef_357 (e := e) j) m := by
    unfold complexDef_357; fun_prop
  have aux_sym_1439 : DifferentiableAt ℂ (fun m => z (complexDef_357 j m)) m :=
    (hz.differentiableAt (h_step_54887.mem_nhds aux_sym_6589)).comp m hcol
  have aux_sym_6646 : ∀ k', DifferentiableAt ℂ (fun m => z (complexDef_357 j m) k') m :=
    fun k' => differentiableAt_pi.mp aux_sym_1439 k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [complexSumDef_65, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (aux_sym_6646 k')
    exact hs.neg.mul ((aux_sym_6646 j).inv h_step_281)
  · simp only [complexSumDef_65, hk, if_false]
    fun_prop

theorem complex_deriv_eq_of_matrix_lem (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_54887 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (aux_sym_6589 : complexDef_357 j m ∈ Ω) (h_step_281 : z (complexDef_357 j m) j ≠ 0)
    (aux_sym_5181 : Matrix.of (complexSumDef_65 z j m) *ᵥ fderiv ℂ z (complexDef_357 j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => complexSumDef_65 z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have h_step_43703 : HasFDerivAt z (fderiv ℂ z (complexDef_357 j m)) (complexDef_357 j m) :=
    (hz.differentiableAt (h_step_54887.mem_nhds aux_sym_6589)).hasFDerivAt
  have h_step_39849 : HasDerivAt (fun t : ℂ => complexDef_357 j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (complexDef_357 j m)
  have aux_sym_5944 : HasDerivAt (fun t : ℂ => z (complexDef_357 j m + t • ξ)) (fderiv ℂ z (complexDef_357 j m) ξ) 0 :=
    h_step_43703.comp_hasDerivAt_of_eq 0 h_step_39849 (by simp)
  have h_step_45489 : ∀ k', HasDerivAt (fun t : ℂ => z (complexDef_357 j m + t • ξ) k') (fderiv ℂ z (complexDef_357 j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp aux_sym_5944 k'
  rw [funext (complex_sum_eq_lem_57 z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (complexDef_357 j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (h_step_45489 k').const_mul _)
    have h_step_18726 : z (complexDef_357 j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using h_step_281
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m + t • ξ) k')
      (d := fun t : ℂ => z (complexDef_357 j m + t • ξ) j) hN.neg (h_step_45489 j) h_step_18726
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun aux_sym_5181 i
    rw [matrix_sum_eq_of_complex_lem_2, Pi.zero_apply] at h1
    have h2 : ∀ k', complexSumDef_65 z j m i k' * fderiv ℂ z (complexDef_357 j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (complexDef_357 j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m) k') /
          z (complexDef_357 j m) j * fderiv ℂ z (complexDef_357 j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [complexSumDef_65]
      · simp [complexSumDef_65, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m) k') / z (complexDef_357 j m) j *
        fderiv ℂ z (complexDef_357 j m) ξ j * z (complexDef_357 j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (complexDef_357 j m) k') * fderiv ℂ z (complexDef_357 j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h_step_281]
    linear_combination (-z (complexDef_357 j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem complex_deriv_eq_zero_of_matrix_lem_2 (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (h_step_54887 : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (aux_sym_6589 : complexDef_357 j m ∈ Ω) (h_step_281 : z (complexDef_357 j m) j ≠ 0)
    (aux_sym_5181 : Matrix.of (complexSumDef_65 z j m) *ᵥ fderiv ℂ z (complexDef_357 j m) ξ = 0) :
    fderiv ℂ (complexSumDef_65 z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => complexSumDef_65 z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (complexSumDef_65 z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (complex_deriv_lem_72 z Ω h_step_54887 hz j m aux_sym_6589 h_step_281).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (complex_deriv_eq_of_matrix_lem z Ω h_step_54887 hz j m ξ aux_sym_6589 h_step_281 aux_sym_5181)

end

theorem aux_lem_4064 : complexDerivDef_6 := by
  intro e r Ω z h_step_54887 hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | complexDef_357 j m ∈ Ω ∧ z (complexDef_357 j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (complexSumDef_65 z j m) *ᵥ fderiv ℂ z (complexDef_357 j m) ξ = 0}
  have h_step_30039 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (complexSumDef_65 z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (complexSumDef_65 z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((complex_deriv_lem_72 z Ω h_step_54887 hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨aux_sym_6589, h_step_281, ξ, hξ, aux_sym_5181⟩ := hm
      show LinearMap.det ((fderiv ℂ (complexSumDef_65 z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact complex_deriv_eq_zero_of_matrix_lem_2 z Ω h_step_54887 hz j m ξ aux_sym_6589 h_step_281 aux_sym_5181
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, complexSumDef_65 z j '' S j) = 0 := MeasureTheory.measure_iUnion_null h_step_30039
  have hD : Dense (⋃ j, complexSumDef_65 z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v aux_sym_6589 aux_sym_6080 hcz ξ hξ
  by_contra aux_sym_8036
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact aux_sym_6080 (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, aux_sym_8036, ?_⟩,
    eq_of_matrix_complex_lem_107 z j c v hj hcz⟩)
  · rw [eq_of_complex_lem_399]; exact aux_sym_6589
  · rw [eq_of_complex_lem_399]; exact hj
  · rw [eq_of_matrix_complex_lem_107 z j c v hj hcz, eq_of_complex_lem_399]; exact hξ

end aux_sym_6671.aux_sym_7188
