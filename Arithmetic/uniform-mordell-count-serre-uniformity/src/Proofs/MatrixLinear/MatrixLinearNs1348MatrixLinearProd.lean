module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs144MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1348
open Finset CombinatoricsGraphNs144

variable (S : System)

theorem matrix_linear_prop_of_prod_lem_4 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.MatrixLinearNs104 x v) {lead : S.B → S.σ} (hl : S.IsWittSubspaceEqPred1426 lead) (hN : S.IsWittSubspaceNeZeroPred14 lead x) (k : S.Frame)
    (hI : ∀ t, S.β (k.2.1 t) = S.β (.inl t))
    (hlead : ∀ s, lead (S.β (.inl s)) = s → k.2.1 s = k.1 (S.β (.inl s)))
    (hxb : ∀ s, x (k.1 (S.β (.inl s))) ≠ 0) (hu : ∀ t, S.wittSubspaceDef_840 lead x k t ≠ 0) :
    mvpolyPolyMvpolyDef S v k.2.1 =
      (∏ s, x (k.1 (S.β (.inl s)))) * (∏ t, S.wittSubspaceDef_840 lead x k t) * S.wittSubspaceDef_178 lead x v k := by
  classical
  set I := k.2.1
  have hlt : ∀ r t, lead (S.β (.inl r)) = r → lead (S.β (.inl t)) = t → S.β (.inl t) = S.β (.inl r) → t = r :=
    fun r t hr ht hb => by rw [← hr, ← ht, hb]
  have hll : ∀ t, lead (S.β (.inl (lead (S.β (.inl t))))) = lead (S.β (.inl t)) := fun t => by rw [hl t]
  have h_step_hyp_15596 : ∀ t, I (lead (S.β (.inl t))) = k.1 (S.β (.inl t)) := fun t => by
    rw [hlead _ (hll t), hl t]
  set L : Matrix S.σ S.σ F := Matrix.of fun r s' => if lead (S.β (.inl r)) = r then
    (if S.β (.inl s') = S.β (.inl r) then x (.inl s') else 0) else (if r = s' then 1 else 0) with hL
  set A : Matrix S.σ S.σ F := Matrix.of fun s t => v s (I t) with hA
  set R : Matrix S.σ S.σ F := Matrix.of fun t' t => (if t' = t then 1 else 0) -
    (if lead (S.β (.inl t)) = t then 0 else
      if t' = lead (S.β (.inl t)) then x (I t) / x (k.1 (S.β (.inl t))) else 0) with hR
  have h_step_hyp_36432 : ∀ r t, (L * A) r t = if lead (S.β (.inl r)) = r then
      (if S.β (.inl t) = S.β (.inl r) then x (I t) else 0) else v r (I t) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases hr : lead (S.β (.inl r)) = r
    · simp only [hL, hA, Matrix.of_apply, hr, if_true, ite_mul, zero_mul]
      rw [← Finset.sum_filter, sum_mem_lem_280 S h, hI t]
    · simp [hL, hA, hr, ite_mul]
  have h_step_hyp_25400 : ∀ r t, (L * A * R) r t = (L * A) r t - (if lead (S.β (.inl t)) = t then 0 else
      (L * A) r (lead (S.β (.inl t))) * (x (I t) / x (k.1 (S.β (.inl t))))) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases ht : lead (S.β (.inl t)) = t
    · simp [hR, ht]
    · simp [hR, ht, mul_sub, Finset.sum_sub_distrib]
  set p : S.σ → Prop := fun s => lead (S.β (.inl s)) ≠ s
  set e := Equiv.sumCompl p
  have h_det_hyp_50 : L.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (L.submatrix e e)]
    have h12 : (L.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ (not_not.mp s'.2))
      simp [Matrix.toBlocks₁₂, e, hL, hr, hrs]
    have h_step_hyp_13094 : (L.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      simp [Matrix.toBlocks₁₁, e, hL, hr, Matrix.one_apply, Subtype.ext_iff]
    have h_step_hyp_13280 : (L.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp only [Matrix.toBlocks₂₂, e, hL, Matrix.of_apply, Matrix.submatrix_apply, Equiv.sumCompl_apply_inr,
        hr, if_true, Matrix.one_apply, Subtype.ext_iff]
      by_cases hrs : r.1 = s'.1
      · have h1 := hN.2 r.1
        rw [hr] at h1
        simp [← hrs, h1]
      · have hb : ¬ S.β (.inl s'.1) = S.β (.inl r.1) := fun hb => hrs (hlt _ _ hr hs hb).symm
        simp [hrs, hb]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13094, h_step_hyp_13280]
    simp
  have h_det_hyp_34 : R.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (R.submatrix e e)]
    have h12 : (R.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ hs)
      simp [Matrix.toBlocks₁₂, e, hR, hs, hrs]
    have h_step_hyp_13094 : (R.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hs : ¬ lead (S.β (.inl s'.1)) = s'.1 := s'.2
      have h_sum_eq_hyp_28 : r.1 ≠ lead (S.β (.inl s'.1)) := fun hh => r.2 (by rw [hh, hll])
      simp [Matrix.toBlocks₁₁, e, hR, hs, h_sum_eq_hyp_28, Matrix.one_apply, Subtype.ext_iff]
    have h_step_hyp_13280 : (R.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp [Matrix.toBlocks₂₂, e, hR, hs, Matrix.one_apply, Subtype.ext_iff]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h_step_hyp_13094, h_step_hyp_13280]
    simp
  set M := (L * A * R).submatrix e e with hM
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl, h_step_hyp_25400, h_step_hyp_36432, hr, ht, if_true, if_false, Matrix.zero_apply, hl t.1, h_step_hyp_15596]
    split_ifs
    · field_simp [hxb t.1]; ring
    · simp
  have h_step_hyp_13280 : M.toBlocks₂₂ = Matrix.diagonal fun r => x (k.1 (S.β (.inl r.1))) := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
    simp only [hM, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      h_step_hyp_25400, h_step_hyp_36432, hr, ht, if_true, sub_zero, Matrix.diagonal_apply, Subtype.ext_iff]
    by_cases log_height_finrank_eq_zero_of_mvpoly_poly_lem : r.1 = t.1
    · have h1 := hlead t.1 ht
      simp [log_height_finrank_eq_zero_of_mvpoly_poly_lem, h1]
    · have hb : ¬ S.β (.inl t.1) = S.β (.inl r.1) := fun hb => log_height_finrank_eq_zero_of_mvpoly_poly_lem (hlt _ _ hr ht hb).symm
      simp [log_height_finrank_eq_zero_of_mvpoly_poly_lem, Ne.symm log_height_finrank_eq_zero_of_mvpoly_poly_lem, hb]
  have h_step_hyp_13094 : ∀ s t : {s // p s}, M.toBlocks₁₁ s t =
      v s.1 (I t.1) - v s.1 (k.1 (S.β (.inl t.1))) * (x (I t.1) / x (k.1 (S.β (.inl t.1)))) := by
    intro s t
    have hs : ¬ lead (S.β (.inl s.1)) = s.1 := s.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl,
      h_step_hyp_25400, h_step_hyp_36432, hs, ht, if_false, h_step_hyp_15596]
  have matrix_eq_zero_lem_168 : S.wittSubspaceDef_178 lead x v k =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.wittSubspaceDef_840 lead x k t)⁻¹) * M.toBlocks₁₁.det := by
    rw [System.wittSubspaceDef_178, ← Matrix.det_mul_row]
    congr 1
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, h_step_hyp_13094]
    have hx := hxb t.1
    have hut := hu t
    field_simp
    ring
  have h_det_hyp_18 : A.det = M.toBlocks₁₁.det * ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    have e1 : (L * A * R).det = A.det := by rw [Matrix.det_mul, Matrix.det_mul, h_det_hyp_50, h_det_hyp_34]; ring
    have hM' := Matrix.fromBlocks_toBlocks M
    rw [← e1, ← Matrix.det_submatrix_equiv_self e, ← hM]
    conv_lhs => rw [← hM']
    rw [h21, Matrix.det_fromBlocks_zero₂₁, h_step_hyp_13280, Matrix.det_diagonal]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ s, x (k.1 (S.β (.inl s))) = (∏ t : {s // p s}, x (k.1 (S.β (.inl t.1)))) *
      ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    rfl
  have coeff_ne_zero_of_val_lem : ∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.wittSubspaceDef_840 lead x k t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (hxb t.1) (hu t)
  have h_det_hyp_40 : M.toBlocks₁₁.det =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.wittSubspaceDef_840 lead x k t)) * S.wittSubspaceDef_178 lead x v k := by
    rw [matrix_eq_zero_lem_168, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [mul_inv_cancel₀ (mul_ne_zero (hxb _) (hu _)), Finset.prod_const_one, one_mul]
  show A.det = _
  rw [h_det_hyp_18, h_det_hyp_40, mvpoly_poly_tot_deg_le_lem_206, Finset.prod_mul_distrib]
  ring

end Arithmetic2.V.PolynomialRingsNs106.MatrixLinearNs1348
