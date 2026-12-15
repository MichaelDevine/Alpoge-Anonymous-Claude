module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2 Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain

namespace MatrixLinearNs2046
variable {L : Type} [Field L] [NumberField L] {w : CoreArithmeticInjNs2 L} {q : ℕ}

theorem witt_subspace_eq_of_prime_spectrum_lem_4 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : matrix_linear_eventually_lem_124 w q (y * y') = matrix_linear_eventually_lem_124 w q y + matrix_linear_eventually_lem_124 w q y' :=
  (WittSubspaceWeightsNs4.witt_subspace_lt_lem_90 L w q hw).2.1 y y' hy hy'

theorem val_ne_zero_lem_90 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) : matrix_linear_eventually_lem_124 w q (y / y') = matrix_linear_eventually_lem_124 w q y - matrix_linear_eventually_lem_124 w q y' := by
  rw [eq_sub_iff_add_eq, ← witt_subspace_eq_of_prime_spectrum_lem_4 hw (div_ne_zero hy hy') hy', div_mul_cancel₀ _ hy']

theorem matrix_linear_le_of_val_lem_2 (hw : Over w q) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) (h : w.valuation L y ≤ w.valuation L y') :
    matrix_linear_eventually_lem_124 w q y' ≤ matrix_linear_eventually_lem_124 w q y := by
  rw [← sub_nonneg, ← val_ne_zero_lem_90 hw hy hy', ← ((WittSubspaceWeightsNs4.witt_subspace_lt_lem_90 L w q hw).2.2 _ (div_ne_zero hy hy')).1, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem sum_prod_mem_lem_106 (hw : Over w q) {ι : Type} (s : Finset ι) {y : ι → L} (hy : ∀ i, y i ≠ 0) :
    matrix_linear_eventually_lem_124 w q (∏ i ∈ s, y i) = ∑ i ∈ s, matrix_linear_eventually_lem_124 w q (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ((WittSubspaceWeightsNs4.witt_subspace_lt_lem_90 L w q hw).2.2 1 one_ne_zero).2.1 (map_one _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, witt_subspace_eq_of_prime_spectrum_lem_4 hw (hy a) (Finset.prod_ne_zero_iff.2 fun i _ => hy i), ih]

theorem matrix_det_prod_eq_zero_lem (hw : Over w q) {d : ℕ} (hd : d < q) : matrix_linear_eventually_lem_124 w q (d.factorial : L) = 0 := by
  rw [matrix_linear_eventually_lem_124, WittSubspaceWeightsNs4.witt_subspace_eq_zero_lem_222 hw fun h => (hw.1.dvd_factorial.1 h).not_gt hd]
  simp

omit [NumberField L] in
theorem matrix_det_prod_eq_lem_40 {s : ℕ} (c : Fin s → L) (r : Fin s → Fin s → L) :
    (Matrix.of fun a => c a • r a).det = (∏ a, c a) * (Matrix.of r).det := Matrix.det_mul_column c (Matrix.of r)

omit [NumberField L] in
theorem matrix_linear_ne_zero_lem_518 {y : L} (h : y ≠ 0 ∧ y ≠ 1) (u : Fin 3) : linearRecurrenceDef_50 u y ≠ 0 ∧ linearRecurrenceDef_34 u y ≠ 0 := by
  fin_cases u <;> simp [linearRecurrenceDef_50, linearRecurrenceDef_34, h.1, sub_ne_zero, h.2.symm]

theorem sum_lt_lem_4 (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : linearRecurrenceDef_50 u (γ y) = γ (linearRecurrenceDef_50 u y) := by
  fin_cases u <;> simp [linearRecurrenceDef_50]

theorem zmodZmodDef_10 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)} (h : IsCoreArithmeticPropPred12 ζ x γ π) (i : Fin d)
    (j : ℕ) : x ((π ^ j) i) = (γ ^ j) (x i) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, AlgEquiv.mul_apply, ← ih, h.2]

theorem val_eq_lem_4 {γ : L ≃ₐ[ℚ] L} (h : ∀ y, w.valuation L (γ y) = w.valuation L y) (j : ℕ) (y : L) :
    w.valuation L ((γ ^ j) y) = w.valuation L y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h, ih]

end MatrixLinearNs2046
open MatrixLinearNs2046

theorem matrix_linear_ne_zero_lem_660 : IsArtinGaloisEqPred1550 := by
  classical
  intro h_step_hyp_18150 h_step_hyp_10118 h_exists_hyp_14 h_eq_hyp_9284 h_step_hyp_38564 h_step_hyp_43650 L _ _ _ d s ζ x g A w q γ π e hgen hw hd hγ hact he diff_det_eq_of_matrix_lem_6
  choose u hu1 hu2 hu3 using fun a => h_step_hyp_38564 L w q (x (A a)) (hgen.ne _).1 (hgen.ne _).2 hw
  have MatrixLinearNs996 : (d.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have abelian_heights_ne_zero_lem_392 := fun a => matrix_linear_ne_zero_lem_518 (hgen.ne (A a)) (u a)
  have hsum : (Matrix.of fun a => ∑ k, (artinGaloisDef_1470 π (u a) (A a) k).deriv_sum_eq_lem_42 ζ x g).det =
      (∏ a, (d.factorial : L) * linearRecurrenceDef_34 (u a) (x (A a))) * (Matrix.of fun a => g (A a)).det := by
    simp only [fun a => (h_step_hyp_10118 L ζ x g π (u a) (A a) hgen.prim).2, smul_smul]
    exact matrix_det_prod_eq_lem_40 _ _
  have p0 : ∀ a, (d.factorial : L) * linearRecurrenceDef_34 (u a) (x (A a)) ≠ 0 := fun a => mul_ne_zero MatrixLinearNs996 (abelian_heights_ne_zero_lem_392 a).2
  have P0 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => p0 a
  obtain ⟨κ, hG, core_arithmetic_eq_lem_15176⟩ := h_eq_hyp_9284 L w (fun a k => (artinGaloisDef_1470 π (u a) (A a) k).deriv_sum_eq_lem_42 ζ x g) (hsum ▸ mul_ne_zero P0 diff_det_eq_of_matrix_lem_6)
  set H : Fin s → LinearRecurrenceSymbolsNs d := fun a => artinGaloisDef_1470 π (u a) (A a) (κ a) with hH
  have matrix_linear_eq_lem_4104 : ∀ a, (H a).ArtinGaloisStruct12 ζ x ≠ 0 := fun a => hgen.prop_fld_280 _ fun h =>
    hG (Matrix.det_eq_zero_of_row_eq_zero a fun j => congrFun h j)
  have abelianHeightsDef_526 : ∀ a, (d.factorial : L) / (H a).ArtinGaloisStruct12 ζ x ≠ 0 := fun a => div_ne_zero MatrixLinearNs996 (matrix_linear_eq_lem_4104 a)
  have MatrixLinearNs1918 := Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => abelianHeightsDef_526 a
  have h_step_hyp_5298 : matrixDetDerivDef ζ x g H = (∏ a, (d.factorial : L) / (H a).ArtinGaloisStruct12 ζ x) * (Matrix.of fun a => (H a).deriv_sum_eq_lem_42 ζ x g).det :=
    matrix_det_prod_eq_lem_40 _ _
  refine ⟨H, fun a => ⟨rfl, fun h => Bool.noConfusion h⟩, h_step_hyp_5298 ▸ mul_ne_zero MatrixLinearNs1918 hG, ?_⟩
  have h1 := matrix_linear_le_of_val_lem_2 hw (hsum ▸ mul_ne_zero P0 diff_det_eq_of_matrix_lem_6) hG core_arithmetic_eq_lem_15176
  rw [hsum, witt_subspace_eq_of_prime_spectrum_lem_4 hw P0 diff_det_eq_of_matrix_lem_6, sum_prod_mem_lem_106 hw _ p0] at h1
  rw [h_step_hyp_5298, witt_subspace_eq_of_prime_spectrum_lem_4 hw MatrixLinearNs1918 hG, sum_prod_mem_lem_106 hw _ abelianHeightsDef_526]
  simp only [fun a => witt_subspace_eq_of_prime_spectrum_lem_4 hw MatrixLinearNs996 (abelian_heights_ne_zero_lem_392 a).2, fun a => val_ne_zero_lem_90 hw MatrixLinearNs996 (matrix_linear_eq_lem_4104 a), matrix_det_prod_eq_zero_lem hw hd, zero_add, zero_sub,
    Finset.sum_neg_distrib, hu2] at h1 ⊢
  have abelian_heights_le_lem_94 : ∀ a j, w.valuation L (linearRecurrenceDef_50 (u a) (x ((π ^ j) (A a)))) = w.valuation L (linearRecurrenceDef_50 (u a) (x (A a))) :=
    fun a j => by rw [zmodZmodDef_10 hact, sum_lt_lem_4, val_eq_lem_4 (h_step_hyp_18150 L w γ hγ.1)]
  have h_val_le_hyp_18 : w.valuation L ζ ≤ 1 :=
    (pow_le_one_iff d.factorial_ne_zero).1 (by rw [← map_pow, hgen.prim.pow_eq_one, map_one])
  have vb : ∀ a, w.valuation L ((H a).ArtinGaloisStruct12 ζ x) ≤ w.valuation L (linearRecurrenceDef_50 (u a) (x (A a))) := fun a => by
    simp only [hH, LinearRecurrenceSymbolsNs.ArtinGaloisStruct12, artinGaloisDef_1470, Bool.false_eq_true, ite_false, add_zero]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow, abelian_heights_le_lem_94]
    exact mul_le_of_le_one_left' (pow_le_one' h_val_le_hyp_18 _)
  have e1 : ∀ a, 1 / (e (A a) : ℝ) ≤ 1 := fun a =>
    (div_le_one (Nat.cast_pos.2 (he _).1)).2 (Nat.one_le_cast.2 (he _).1)
  set matrixLinearDef_886 : Fin s → ℝ := fun a => matrix_linear_eventually_lem_124 w q ((H a).ArtinGaloisStruct12 ζ x) - matrix_linear_eventually_lem_124 w q (linearRecurrenceDef_50 (u a) (x (A a))) +
    if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1 with h_le_hyp_10248
  have s0 : ∀ a, 0 ≤ matrixLinearDef_886 a := fun a => by
    refine add_nonneg (sub_nonneg.2 (matrix_linear_le_of_val_lem_2 hw (matrix_linear_eq_lem_4104 a) (abelian_heights_ne_zero_lem_392 a).1 (vb a))) ?_
    split_ifs
    exacts [sub_nonneg.2 (e1 a), zero_le_one]
  have s1 : ∀ a, w.valuation L ((H a).ArtinGaloisStruct12 ζ x) ≠ 1 → 1 ≤ matrixLinearDef_886 a := fun a ha => by
    have low := matrix_linear_le_of_val_lem_2 hw (matrix_linear_eq_lem_4104 a) (abelian_heights_ne_zero_lem_392 a).1 (vb a)
    simp only [h_le_hyp_10248]
    split_ifs with hc
    · rw [hu3 a hc] at low ⊢
      obtain ⟨norm_le_of_matrix_abs_lem_2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := h_exists_hyp_14 h_step_hyp_43650 L ζ x w q γ π (u a) (A a) (κ a) (e (A a)) hgen.prim hact
      suffices 1 / (e (A a) : ℝ) ≤ matrix_linear_eventually_lem_124 w q ((H a).ArtinGaloisStruct12 ζ x) by linarith
      by_cases hk : (κ a : ℕ) = 0
      · rw [hk, pow_zero, one_mul] at norm_le_of_matrix_abs_lem_2
        have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H a).ArtinGaloisStruct12 ζ x) := norm_le_of_matrix_abs_lem_2
        obtain ⟨n, hn⟩ := h_step_hyp_43650 L w q _ hw fun h hh => (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
        have pos : 0 < matrix_linear_eventually_lem_124 w q ((H a).ArtinGaloisStruct12 ζ x) :=
          low.lt_of_ne fun h => ha (((WittSubspaceWeightsNs4.witt_subspace_lt_lem_90 L w q hw).2.2 _ (matrix_linear_eq_lem_4104 a)).2.2 h.symm)
        rw [hn] at pos ⊢
        exact (e1 a).trans (by exact_mod_cast pos)
      · refine matrix_linear_mem_of_mvpoly_poly_lem_134 hw hd hγ hk (he _).1 (fun j => ?_) (fun j => (abelian_heights_le_lem_94 a j).trans_le (hu1 a)) (matrix_linear_eq_lem_4104 a)
        rw [zmodZmodDef_10 hact, ← AlgEquiv.mul_apply, pow_mul_comm, AlgEquiv.mul_apply, (he _).2]
    · linarith
  have key : IsValEqPred ζ x w H ≤ ∑ a, matrixLinearDef_886 a := by
    rw [IsValEqPred]
    split_ifs with core_arithmetic_eq_lem_7230
    · exact Finset.sum_nonneg fun a _ => s0 a
    · obtain ⟨a, ha⟩ := not_forall.1 core_arithmetic_eq_lem_7230
      exact (s1 a ha).trans (Finset.single_le_sum (fun a _ => s0 a) (Finset.mem_univ a))
  simp only [h_le_hyp_10248, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key ⊢
  linarith

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
