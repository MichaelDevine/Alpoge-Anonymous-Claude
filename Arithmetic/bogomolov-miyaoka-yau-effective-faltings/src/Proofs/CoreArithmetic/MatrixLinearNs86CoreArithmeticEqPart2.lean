import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_4122 : IsMatrixLinearEqPred174 := by
  intro cl artin_galois_le_lem_818 co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.deriv_sum_eq_of_coeff_lem i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have deriv_sum_eq_of_coeff_lem := fun i => (matrix_linear_exists_lem_470 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.suppSumProdDef 0 h → y.suppSumProdDef 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1 (hI.combinatoricsGraphDef_72.2 y hy) h).1
  have IsCoreArithmeticLtPred24 := fun β : S.CoreArithmeticNs3758 => co L _ (S.X _) β.2 (coreArithmeticDef_2488 M β) (hM.par β).2.1
  have core_arithmetic_eq_lem_14220 : ∀ x ∈ D, ∀ j, MatrixLinearExpansionNs b.1 (x.mvpoly_poly_tot_deg_exists_lem (cen M x) j (a (cen M x))) ((M.sp x).2.mvpoly_poly_tot_deg_exists_lem (coreArithmeticDef_2488 M (M.sp x)) j
      (coreArithmeticDef_2802 M a (M.sp x).1 * (S.X _).D (coreArithmeticDef_2488 M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun h_mem_hyp_2138 => hy (hI.marks.1 h_mem_hyp_2138 hx e)) _
      (y.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 ((hM.par _).1.1 y (Or.inl e)) (y.artin_galois_eq_lem_1500 cl.val_fld_270 _))) j
    rwa [deriv_sum_eq_of_coeff_lem _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.convexMeasureDef_14, a (M.par β) / M.par β ∈ M.CoreArithmeticNs16 β ∧
      M.red β.1 (a (M.par β) / M.par β) = coreArithmeticDef_2488 M β ^ (-1 : ℤ) * (coreArithmeticDef_2802 M a β.1 * (S.X _).D (coreArithmeticDef_2488 M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_ne_zero_hyp_1878⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have h_mem_hyp_2138 : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.artin_galois_ne_zero_lem_92.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.matrix_linear_iff_lem_570 h_ne_zero_hyp_1878).1 ((hM.par (S.matrix_linear_eq_lem_3368 β)).1.1 y (M.core_arithmetic_iff_lem_572.2 hy))
      have h3 := cl.val_eq_lem_308 Ω F y _ _ p0 h_ne_zero_hyp_1878
      rw [hc, cl.val_fld_270 Ω F y c c0] at h3
      have h4 := (y.matrix_linear_iff_lem_570 p0).1 h1
      simpa [div_eq_mul_inv] using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (reg y h_mem_hyp_2138 _ h1) (y.core_arithmetic_ne_zero_lem_790 cl p0 (by omega))
    · rw [hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_23342 ((le _ _).trans (hM.par β).1.2.1) (artin_galois_le_lem_818.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        deriv_sum_eq_of_coeff_lem _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, coreArithmeticDef_2488]
  have val : ∀ β ∈ S.convexMeasureDef_14, ∀ y, M.Over y β →
      MatrixLinearExpansionNs b.1 (y.val (a (M.par β) / M.par β)) (IsCoreArithmeticLePred472 S (coreArithmeticDef_2802 M a) (coreArithmeticDef_2488 M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(IsCoreArithmeticLtPred24 β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (IsCoreArithmeticLtPred24 β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => core_arithmetic_eq_lem_14220 x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((IsCoreArithmeticLtPred24 _).2.2.2.2.1 _ _).2 fun l hl => (core_arithmetic_eq_lem_14220 x hx l).convex_measure_mem_lem_14 ?_
      rw [((co Ω F X x _ (hI.combinatoricsGraphDef_72.1 x hx).1).2.2.2.2.1 _ _).1 (hI.combinatoricsGraphDef_72.1 x hx).2 l hl]
      simp [MatrixLinearExpansionNs]
    · refine ((IsCoreArithmeticLtPred24 _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((IsCoreArithmeticLtPred24 _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (IsCoreArithmeticLtPred24 β).2.2.1] at this
      simpa using this
    · rw [coreArithmeticDef_2488, ← deriv_sum_eq_of_coeff_lem _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.core_arithmetic_iff_lem_156.1 c2)
  · obtain ⟨y, hy⟩ := hM.core_arithmetic_le_of_exp_norm_lem β
    have hβ' := S.artin_galois_ne_zero_lem_92.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.core_arithmetic_iff_lem_572.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_ne_zero_hyp_1878⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.matrix_linear_eq_lem_3368 β)) / M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.artin_galois_mem_lem_22 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816 ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.core_arithmetic_iff_lem_572.2 hy)), e, y.val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816] at this

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
