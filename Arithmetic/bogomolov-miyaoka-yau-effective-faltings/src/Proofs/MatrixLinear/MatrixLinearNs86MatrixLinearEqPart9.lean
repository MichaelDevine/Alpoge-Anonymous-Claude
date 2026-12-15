import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem matrix_linear_eq_lem_3156 : IsMatrixLinearEqPred1944 := by
  intro cl polynomial_rings_eq_lem_4466 co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have deriv_sum_eq_of_coeff_lem := fun i => (matrix_linear_exists_lem_470 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have sumDef_142 : ∀ j i, M.val_le_lem_110 X n i (q j) ≤ 1 := fun j => (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn (hq j) 1).1 ((sum_le_lem_1456 hon).1 j).le
  have sum_ne_zero_of_abs_lem : ∀ x ∈ D, ∀ h, (∀ i, M.val_le_lem_110 X n i h ≤ 1) → (∀ y ∉ D, y.suppSumProdDef (-(n * X.K y)) h) → ∀ j,
      MatrixLinearExpansionNs b.1 (coeff_eq_lem_6 X n (cen M x) x j (sum_eq_lem_6 X n a h))
        (IsCoreArithmeticEqPred1172 S n (coreArithmeticDef_2488 M) (M.sp x) j (IsCoreArithmeticEqPred2178 S n (coreArithmeticDef_2802 M a) (M.norm_le_lem_972 X n h))) := fun x hx h core_arithmetic_eq_lem_15176 hr j => by
    rw [← show M.norm_le_lem_972 X n (sum_eq_lem_6 X n a h) = _ from funext fun i => (deriv_sum_eq_of_coeff_lem i h (core_arithmetic_eq_lem_15176 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (deriv_sum_eq_of_coeff_lem _ h (core_arithmetic_eq_lem_15176 _)).1 (fun y hy e => ?_) j
    have h_mem_hyp_2138 : y ∉ D := fun h_mem_hyp_2138 => hy (hI.marks.1 h_mem_hyp_2138 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1 (hI.combinatoricsGraphDef_72.2 y h_mem_hyp_2138) h).2 n (hr y h_mem_hyp_2138)
  have euclid_norm_eq_lem_8 := fun x hx j => sum_ne_zero_of_abs_lem x hx (q j) (sumDef_142 j) fun y _ => by simpa using (artin_galois_iff_lem_136 cl).1 (hq j) y
  have tail := fun j i => sum_le_lem_716 hM (n := n) (i := i) D fun x hx => sum_le_lem_716 hM (Finset.range N) fun l _ =>
    core_arithmetic_le_lem_5266 hM (euclid_norm_eq_lem_8 x hx j (matrix_linear_eq_lem_8260 l)) ((he x hx).2 l i)
  have polynomial_rings_eq_lem : ∀ j j', ∃ l : L, MatrixLinearExpansionNs b.1 (m j j') l := fun j j' => by
    refine ((matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).1 _).1 (((sum_le_lem_1456 hon).2 (m j) j').trans ?_)
    rw [matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (core_arithmetic_le_lem_6352 hM (deriv_sum_eq_of_coeff_lem i _ (sumDef_142 j i)).1 (tail j i).1).1
  choose m' hm' using polynomial_rings_eq_lem
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sum_mem_lem_1656 _ fun j _ => hm' j j).add (sum_mem_lem_1656 _ fun x hx => sum_mem_lem_1656 _ fun j _ =>
      (sum_ne_zero_of_abs_lem x hx _ ((he x hx).2 j) (fun y hy => ?_) _).core_arithmetic_prop_lem_12
        (((norm_le_lem_972 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (core_arithmetic_le_lem_5498 _)))
    have coeff_ne_zero_of_val_lem : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne coeff_ne_zero_of_val_lem] using (artin_galois_iff_lem_136 cl).1 ((he x hx).1 j).1 y
  · have hd := sum_le_lem_716 hM (n := n) (i := i) Finset.univ fun l _ => core_arithmetic_le_lem_5266 hM (hm' j l) (sumDef_142 l i)
    have := (core_arithmetic_le_lem_5116 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (deriv_sum_eq_of_coeff_lem i _ (sumDef_142 j i)).2] at this
    simpa [Finset.sum_apply] using this

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
