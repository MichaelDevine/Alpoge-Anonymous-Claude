import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs792DiffOnDiff
import Proofs.LinearRecurrence.LinearRecurrenceNs2NormEventuallySeparable

noncomputable section

open Set Filter Topology Metric Polynomial Matrix

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

variable {k d : ℕ}

private def matrixMatrixDef_4 (b : ℂ × ℂ → Fin k → ℂ) (u : Plane k d) (T : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum

private def matrixMatrixDef_18 (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (u : Plane k d) (T : ℂ) : Fin k → ℂ :=
  fun a => ((u.F T).roots.map fun Y => e (T, Y) * b (T, Y) a).sum

private theorem diff_det_eq_of_matrix_lem_8 {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) : DifferentiableAt ℂ (fun T => (A T).det) T₀ := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem diff_eq_of_matrix_lem {A : ℂ → Matrix (Fin k) (Fin k) ℂ} {v : ℂ → Fin k → ℂ} {T₀ : ℂ}
    (hA : ∀ i j, DifferentiableAt ℂ (fun T => A T i j) T₀) (core_arithmetic_eq_lem_15176 : ∀ i, DifferentiableAt ℂ (fun T => v T i) T₀)
    (h : (A T₀).det ≠ 0) : DifferentiableAt ℂ (fun T => (A T)⁻¹ *ᵥ v T) T₀ := by
  have hadj : ∀ i j, DifferentiableAt ℂ (fun T => (A T).adjugate i j) T₀ := by
    intro i j
    simp only [Matrix.adjugate_apply]
    refine diff_det_eq_of_matrix_lem_8 fun r c => ?_
    by_cases hr : r = j
    · subst hr; simp
    · simpa [Matrix.updateRow_ne hr] using hA r c
  rw [differentiableAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  exact (((diff_det_eq_of_matrix_lem_8 hA).inv h).mul (hadj i j)).mul (core_arithmetic_eq_lem_15176 j)

private theorem det_card_le_of_matrix_lem_2 {A : Matrix (Fin k) (Fin k) ℂ} {M : ℝ} (h : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ k.factorial * M ^ k := by
  rw [Matrix.det_apply']
  calc _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := by
        gcongr with σ
        have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
        rw [norm_mul, hs, one_mul, norm_prod]
        calc ∏ i, ‖A (σ i) i‖ ≤ ∏ _i : Fin k, M := by
              gcongr with i; exact h _ _
          _ = M ^ k := by simp
    _ = _ := by simp [Fintype.card_perm]

private theorem det_norm_le_of_separable_lem (u : Plane k d) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) {T : ℂ} {M : ℝ}
    (hsep : (u.F T).Separable) (IsPolyCoeffNatDegLePred6 : (u.F T).natDegree = k) (diff_det_eq_of_matrix_lem_6 : (matrixMatrixDef_4 b u T).det ≠ 0)
    (hb : ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M) :
    (∀ Y, (u.F T).IsRoot Y → e (T, Y) = ∑ a, ((matrixMatrixDef_4 b u T)⁻¹ *ᵥ matrixMatrixDef_18 b e u T) a * b (T, Y) a) ∧
    ∀ a, ‖((matrixMatrixDef_4 b u T)⁻¹ *ᵥ matrixMatrixDef_18 b e u T) a‖ ^ 2 * ‖(matrixMatrixDef_4 b u T).det‖ ≤ ((k.factorial : ℝ) * M ^ k) ^ 2 := by
  set R := (u.F T).roots.toFinset with hR
  have hnd : (u.F T).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : Fintype.card R = k := by
    rw [Fintype.card_coe, hR, Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, IsPolyCoeffNatDegLePred6]
  let σ : Fin k ≃ R := (Fintype.equivFinOfCardEq hcard).symm
  have hsum : ∀ φ : ℂ → ℂ, ((u.F T).roots.map φ).sum = ∑ j, φ (σ j) := by
    intro φ
    have h1 : (u.F T).roots = R.val := by rw [hR, Multiset.toFinset_val, hnd.dedup]
    rw [h1, ← Finset.sum_eq_multiset_sum, ← Finset.sum_coe_sort]
    exact (Equiv.sum_comp σ fun y : R => φ y).symm
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j a => b (T, σ j) a
  let E : Fin k → ℂ := fun j => e (T, σ j)
  have hG : matrixMatrixDef_4 b u T = Bᵀ * B := by
    ext a a'
    simp only [matrixMatrixDef_4, Matrix.of_apply, hsum, Matrix.mul_apply, Matrix.transpose_apply, B]
  have core_arithmetic_eq_lem_15176 : matrixMatrixDef_18 b e u T = Bᵀ *ᵥ E := by
    funext a
    simp only [matrixMatrixDef_18, hsum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, E, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h_det_eq_hyp_22 : (matrixMatrixDef_4 b u T).det = B.det ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose]; ring
  have hB : B.det ≠ 0 := by
    intro h0; apply diff_det_eq_of_matrix_lem_6; rw [h_det_eq_hyp_22, h0]; ring
  have h_ne_zero_hyp_2002 : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have h_det_hyp_24 : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
  have hg : (matrixMatrixDef_4 b u T)⁻¹ *ᵥ matrixMatrixDef_18 b e u T = B⁻¹ *ᵥ E := by
    rw [hG, core_arithmetic_eq_lem_15176, Matrix.mul_inv_rev, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ h_det_hyp_24, Matrix.mul_one]
  rw [hg]
  refine ⟨fun Y hY => ?_, fun a => ?_⟩
  · have h_step_hyp_18884 : Y ∈ R := by
      rw [hR, Multiset.mem_toFinset, Polynomial.mem_roots hsep.ne_zero]; exact hY
    obtain ⟨j, hj⟩ := σ.surjective ⟨Y, h_step_hyp_18884⟩
    have hY' : Y = (σ j : ℂ) := by rw [hj]
    have h2 : B *ᵥ (B⁻¹ *ᵥ E) = E := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h_ne_zero_hyp_2002, Matrix.one_mulVec]
    have h3 := congrFun h2 j
    simp only [Matrix.mulVec, dotProduct, B, E, Matrix.of_apply] at h3
    rw [hY', ← h3]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have h_step_hyp_1538 : ∀ i j, ‖(B.updateCol a E) i j‖ ≤ M := by
      intro i j
      have hr : (u.F T).IsRoot (σ i : ℂ) := by
        have h' : (σ i : ℂ) ∈ (u.F T).roots.toFinset := (σ i).2
        exact (Polynomial.mem_roots hsep.ne_zero).1 (Multiset.mem_toFinset.1 h')
      by_cases hj : j = a
      · subst hj; simpa [E] using (hb _ hr).2
      · rw [Matrix.updateCol_ne hj]
        exact (norm_le_pi_norm (b (T, σ i)) j).trans (hb _ hr).1
    have hD := det_card_le_of_matrix_lem_2 h_step_hyp_1538
    have hga : (B⁻¹ *ᵥ E) a = (B.det)⁻¹ * (B.updateCol a E).det := by
      rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
        Matrix.cramer_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hga, h_det_eq_hyp_22, norm_mul, norm_pow, norm_inv, mul_pow, inv_pow, mul_assoc, mul_comm _ (‖B.det‖ ^ 2),
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hB)), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hD 2

theorem combinatorics_graph_eq_lem_5894 : IsSchemesCurvesEqPred238 := by
  intro hP k d u O b e c M hk hO hc hu hz diff_det_eq_of_matrix_lem_6
  obtain ⟨-, -, h_eq_hyp_1636⟩ := hP k d hk
  obtain ⟨h_step_hyp_18768, hfin, -, h_step_hyp_47926, h_step_hyp_59684⟩ := h_eq_hyp_1636 u
  have h_separable_eq_hyp_2 : (coeff_le_lem_2 u.2).Separable := hu.2
  have coeff_ne_zero_of_val_lem : ∀ T, (u.F T).Separable → (coeff_le_lem_2 u.2).eval T ≠ 0 := by
    intro T hT h0
    obtain ⟨n, hn, hsum⟩ := hu.1 T
    have hnk : n = k := by
      have := (hn.and (h_step_hyp_47926 T hT)).exists
      obtain ⟨r, h1, h2⟩ := this
      exact h1.symm.trans h2
    subst hnk
    have : (coeff_le_lem_2 u.2).rootMultiplicity T = 0 := by omega
    rw [Polynomial.rootMultiplicity_eq_zero_iff] at this
    exact h_separable_eq_hyp_2.ne_zero (this h0)
  have h_eq_hyp_2374 : ∀ T ∈ O, (u.F T).Separable → (matrixMatrixDef_4 b u T).det ≠ 0 := by
    intro T hT hs h0
    have h1 := diff_det_eq_of_matrix_lem_6 T hT hs
    have h2 : (Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det = 0 := h0
    rw [h2, norm_zero] at h1
    have : ‖(coeff_le_lem_2 u.2).eval T‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hc) (norm_nonneg _)
    exact coeff_ne_zero_of_val_lem T hs (norm_eq_zero.1 this)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ T ∈ O, (u.F T).Separable → ∀ Y, (u.F T).IsRoot Y → ‖b (T, Y)‖ ≤ M ∧ ‖e (T, Y)‖ ≤ M :=
    fun T hT hs Y hY => ⟨(hz (T, Y) ⟨hT, hs, hY⟩).2.1, (hz (T, Y) ⟨hT, hs, hY⟩).2.2.1⟩
  set g : ℂ → Fin k → ℂ := fun T => (matrixMatrixDef_4 b u T)⁻¹ *ᵥ matrixMatrixDef_18 b e u T with hg
  have hgd : DifferentiableOn ℂ g (O \ {T | ¬(u.F T).Separable}) := by
    intro T₀ hT₀
    have hs₀ : (u.F T₀).Separable := not_not.1 hT₀.2
    obtain ⟨W, hW, h_step_hyp_59828, Y, h_tot_deg_le_hyp_96, h_step_hyp_59806⟩ := CombinatoricsGraphNs792.diff_on_diff_separable_mem_lem hP hk u hs₀
    set R := (u.F T₀).roots.toFinset with hR
    have h_mem_hyp_204 : W ∈ 𝓝 T₀ := hW.mem_nhds h_step_hyp_59828
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ y ∈ R, ∀ T ∈ W, (u.F T).IsRoot (Y y T) := by
      intro y hy T hT
      have hm : Y y T ∈ (u.F T).roots := by rw [(h_step_hyp_59806 T hT).2]; exact Multiset.mem_map_of_mem _ hy
      exact (Polynomial.mem_roots (h_step_hyp_59806 T hT).1.ne_zero).1 hm
    have h_mem_hyp_2010 : ∀ y ∈ R, (T₀, Y y T₀) ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem O := fun y hy => ⟨hT₀.1, hs₀, witt_subspace_prop_of_mvpoly_poly_lem_138 y hy T₀ h_step_hyp_59828⟩
    have h_mem_hyp_3012 : ∀ y ∈ R, DifferentiableAt ℂ (fun T => (T, Y y T)) T₀ := fun y hy =>
      differentiableAt_id.prodMk ((h_tot_deg_le_hyp_96 y hy).differentiableAt h_mem_hyp_204)
    have h_eq_hyp_922 : ∀ y ∈ R, ∀ a, DifferentiableAt ℂ (fun T => b (T, Y y T) a) T₀ := by
      intro y hy a
      have h1 : DifferentiableAt ℂ b (T₀, Y y T₀) := (hz _ (h_mem_hyp_2010 y hy)).1.differentiableAt
      exact differentiableAt_pi.1 (h1.comp T₀ (h_mem_hyp_3012 y hy)) a
    have h_ideal_eq_hyp_48 : ∀ y ∈ R, ∀ᶠ T in 𝓝 T₀, e (T, Y y T) = e (T₀, Y y T₀) := by
      intro y hy
      have ht : Tendsto (fun T => (T, Y y T)) (𝓝 T₀) (𝓝[u.polynomial_rings_mem_of_has_deriv_deriv_lem univ] (T₀, Y y T₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(h_mem_hyp_3012 y hy).continuousAt.tendsto,
          Filter.mem_of_superset h_mem_hyp_204 fun T hT => ⟨mem_univ _, (h_step_hyp_59806 T hT).1, witt_subspace_prop_of_mvpoly_poly_lem_138 y hy T hT⟩⟩
      exact ht.eventually (hz _ (h_mem_hyp_2010 y hy)).2.2.2
    have h_step_hyp_19612 : ∀ φ : ℂ → ℂ → ℂ, ∀ T ∈ W, ((u.F T).roots.map (φ T)).sum = ∑ y ∈ R, φ T (Y y T) := by
      intro φ T hT
      rw [(h_step_hyp_59806 T hT).2, Multiset.map_map]
      rfl
    have hA : ∀ a a', DifferentiableAt ℂ (fun T => matrixMatrixDef_4 b u T a a') T₀ := by
      intro a a'
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, b (T, Y y T) a * b (T, Y y T) a') T₀ :=
        DifferentiableAt.fun_sum fun y hy => (h_eq_hyp_922 y hy a).mul (h_eq_hyp_922 y hy a')
      refine hd.congr_of_eventuallyEq (Filter.mem_of_superset h_mem_hyp_204 fun T hT => ?_)
      exact h_step_hyp_19612 (fun T Y => b (T, Y) a * b (T, Y) a') T hT
    have core_arithmetic_eq_lem_15176 : ∀ a, DifferentiableAt ℂ (fun T => matrixMatrixDef_18 b e u T a) T₀ := by
      intro a
      have hd : DifferentiableAt ℂ (fun T => ∑ y ∈ R, e (T₀, Y y T₀) * b (T, Y y T) a) T₀ :=
        DifferentiableAt.fun_sum fun y hy => (h_eq_hyp_922 y hy a).const_mul _
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [h_mem_hyp_204, (Filter.eventually_all_finset R).2 h_ideal_eq_hyp_48] with T hT h_step_hyp_45116
      rw [matrixMatrixDef_18, h_step_hyp_19612 (fun T Y => e (T, Y) * b (T, Y) a) T hT]
      exact Finset.sum_congr rfl fun y hy => by rw [h_step_hyp_45116 y hy]
    exact (diff_eq_of_matrix_lem hA core_arithmetic_eq_lem_15176 (h_eq_hyp_2374 T₀ hT₀.1 hs₀)).differentiableWithinAt
  obtain ⟨f, hf, hfg⟩ := LinearRecurrenceNs2.diff_on_diff_mem_lem_8 (K := ((k.factorial : ℝ) * M ^ k) ^ 2) h_separable_eq_hyp_2 hc hO
    hfin hgd (by
      intro T hT a
      have hs : (u.F T).Separable := not_not.1 hT.2
      have h1 := (det_norm_le_of_separable_lem u b e hs (h_step_hyp_18768 T).2 (h_eq_hyp_2374 T hT.1 hs) (supp_coeff_le_of_mvpoly_poly_lem_80 T hT.1 hs)).2 a
      have h2 : c * ‖(coeff_le_lem_2 u.2).eval T‖ ≤ ‖(matrixMatrixDef_4 b u T).det‖ := diff_det_eq_of_matrix_lem_6 T hT.1 hs
      calc c * ‖(coeff_le_lem_2 u.2).eval T‖ * ‖g T a‖ ^ 2 ≤ ‖(matrixMatrixDef_4 b u T).det‖ * ‖g T a‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [mul_comm]; exact h1)
  refine ⟨f, hf, fun z hz' => ?_⟩
  obtain ⟨h_mem_hyp_2126, hs, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hz'
  rw [hfg z.1 ⟨h_mem_hyp_2126, not_not.2 hs⟩]
  exact (det_norm_le_of_separable_lem u b e hs (h_step_hyp_18768 z.1).2 (h_eq_hyp_2374 z.1 h_mem_hyp_2126 hs) (supp_coeff_le_of_mvpoly_poly_lem_80 z.1 h_mem_hyp_2126 hs)).1 z.2 witt_subspace_prop_of_mvpoly_poly_lem_138

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
