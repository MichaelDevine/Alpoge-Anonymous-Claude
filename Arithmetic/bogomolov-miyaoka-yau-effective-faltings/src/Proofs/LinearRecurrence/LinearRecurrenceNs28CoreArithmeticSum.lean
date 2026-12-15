import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs28

variable {k d : ℕ}

private theorem core_arithmetic_prop_of_sum_lem_102 (u : Plane k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : CoreArithmeticNs30 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [Plane.F, eval_finsetSum, mul_assoc]

private theorem linear_recurrence_eq_lem_182 :
    ContDiff ℂ 1 fun z : (Plane k d × ℂ) × ℂ => (z.1.1.F z.1.2).eval z.2 := by
  simp only [core_arithmetic_prop_of_sum_lem_102]
  fun_prop

theorem cont_eventually_of_separable_lem {w₀ : Plane k d × ℂ} {Y₀ : ℂ} (hs : (w₀.1.F w₀.2).Separable)
    (hr : (w₀.1.F w₀.2).IsRoot Y₀) :
    ∃ (S : Set ((Plane k d × ℂ) × ℂ)) (V : Set (Plane k d × ℂ)) (g : Plane k d × ℂ → ℂ),
      IsOpen S ∧ IsOpen V ∧ (w₀, Y₀) ∈ S ∧ w₀ ∈ V ∧ ContinuousOn g V ∧ DifferentiableAt ℂ g w₀ ∧
      (∀ w ∈ V, (w, g w) ∈ S ∧ (w.1.F w.2).IsRoot (g w)) ∧
      ∀ z ∈ S, (z.1.1.F z.1.2).IsRoot z.2 → z.1 ∈ V ∧ g z.1 = z.2 := by
  set P : (Plane k d × ℂ) × ℂ → ℂ := fun z => (z.1.1.F z.1.2).eval z.2
  set Φ : (Plane k d × ℂ) × ℂ → (Plane k d × ℂ) × ℂ := fun z => (z.1, P z)
  set z₀ : (Plane k d × ℂ) × ℂ := (w₀, Y₀)
  have hP : HasStrictFDerivAt P (fderiv ℂ P z₀) z₀ :=
    (linear_recurrence_eq_lem_182.contDiffAt).hasStrictFDerivAt one_ne_zero
  set L := fderiv ℂ P z₀
  set D : ((Plane k d × ℂ) × ℂ) →L[ℂ] ((Plane k d × ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Plane k d × ℂ) ℂ).prod L
  have hΦ : HasStrictFDerivAt Φ D z₀ := hasStrictFDerivAt_fst.prodMk hP
  have val_fld_5668 : L (0, 1) = (derivative (w₀.1.F w₀.2)).eval Y₀ := by
    have h1 : HasFDerivAt (fun y : ℂ => P (w₀, y)) (L.comp (ContinuousLinearMap.inr ℂ _ ℂ)) Y₀ :=
      hP.hasFDerivAt.comp Y₀ (hasFDerivAt_prodMk_right w₀ Y₀)
    have h2 : HasDerivAt (fun y : ℂ => P (w₀, y)) (L (0, 1)) Y₀ := by
      simpa using h1.hasDerivAt
    exact h2.unique (Polynomial.hasDerivAt (w₀.1.F w₀.2) Y₀)
  have coeff_ne_zero_of_val_lem : L (0, 1) ≠ 0 := by
    rw [val_fld_5668]
    have := hs.aeval_derivative_ne_zero (x := Y₀) (by simpa [aeval_def] using hr)
    simpa [aeval_def] using this
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).mpr fun v core_arithmetic_eq_lem_15176 => ?_
    have h1 : v.1 = 0 := congrArg Prod.fst core_arithmetic_eq_lem_15176
    have matrix_linear_eq_lem_4296 : v = v.2 • ((0, 1) : (Plane k d × ℂ) × ℂ) := by
      ext1
      · simp [h1]
      · simp
    have h2 : L v = 0 := congrArg Prod.snd core_arithmetic_eq_lem_15176
    rw [matrix_linear_eq_lem_4296, map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [matrix_linear_eq_lem_4296, h2.resolve_right coeff_ne_zero_of_val_lem, zero_smul]
  set e := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj)
  have he : ((e : _ ≃L[ℂ] _) : ((Plane k d × ℂ) × ℂ) →L[ℂ] ((Plane k d × ℂ) × ℂ)) = D := by
    exact ContinuousLinearMap.ext fun v => rfl
  rw [← he] at hΦ
  set H := hΦ.toOpenPartialHomeomorph Φ
  have hcoe : ∀ z, H z = Φ z := fun z => congrFun (hΦ.toOpenPartialHomeomorph_coe) z
  have hz₀ : z₀ ∈ H.source := hΦ.mem_toOpenPartialHomeomorph_source
  have h_step_hyp_16684 : Φ z₀ = (w₀, 0) := Prod.ext rfl hr
  have h_step_hyp_18170 : Continuous fun w : Plane k d × ℂ => (w, (0 : ℂ)) := continuous_id.prodMk continuous_const
  refine ⟨H.source, {w | (w, 0) ∈ H.target}, fun w => (H.symm (w, 0)).2, H.open_source,
    H.open_target.preimage h_step_hyp_18170, hz₀, ?_, ?_, ?_, ?_, ?_⟩
  · show (w₀, (0 : ℂ)) ∈ H.target
    rw [← h_step_hyp_16684]
    exact hΦ.image_mem_toOpenPartialHomeomorph_target
  · exact continuous_snd.comp_continuousOn (H.continuousOn_symm.comp h_step_hyp_18170.continuousOn fun w hw => hw)
  · have h1 : DifferentiableAt ℂ (hΦ.localInverse Φ _ z₀) (w₀, 0) := by
      rw [← h_step_hyp_16684]
      exact hΦ.to_localInverse.differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : Plane k d × ℂ => (w, (0 : ℂ))) w₀ :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (h1.comp w₀ h2).snd
  · intro w hw
    have hx := H.map_target hw
    have hx2 := H.right_inv hw
    rw [hcoe] at hx2
    have e1 : (H.symm (w, 0)).1 = w := congrArg Prod.fst hx2
    have e2 : P (H.symm (w, 0)) = 0 := congrArg Prod.snd hx2
    refine ⟨?_, ?_⟩
    · have : (w, (H.symm (w, 0)).2) = H.symm (w, 0) := Prod.ext e1.symm rfl
      rw [this]
      exact hx
    · have matrix_linear_eq_lem_9940 : (H.symm (w, 0)).1.1.F (H.symm (w, 0)).1.2 = w.1.F w.2 := by rw [e1]
      show eval _ _ = 0
      rw [← matrix_linear_eq_lem_9940]
      exact e2
  · intro z hz witt_subspace_prop_of_mvpoly_poly_lem_138
    have h_eq_hyp_240 : Φ z = (z.1, 0) := Prod.ext rfl witt_subspace_prop_of_mvpoly_poly_lem_138
    have hmem := H.map_source hz
    rw [hcoe, h_eq_hyp_240] at hmem
    refine ⟨hmem, ?_⟩
    have hl := H.left_inv hz
    rw [hcoe, h_eq_hyp_240] at hl
    exact congrArg Prod.snd hl

end Arithmetic2.MilnorWood.LinearRecurrenceNs140.LinearRecurrenceNs28
