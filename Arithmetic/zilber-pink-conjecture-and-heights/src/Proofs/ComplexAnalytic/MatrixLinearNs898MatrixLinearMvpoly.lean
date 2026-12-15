import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs898Prime258
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {S : MatrixLinearNs1734 r ℝ} (hS : S.IsSymm) {c t : ℝ} (h : ∀ i j, |S i j| ≤ c) (ht : r * c < t) :
    (S + t • (1 : MatrixLinearNs1734 r ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hS.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)
  have h2 : ∑ i, ∑ j, -(c / 2 * (x i * x i + x j * x j)) ≤ x ⬝ᵥ S *ᵥ x := Finset.sum_le_sum fun i _ => by
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a.1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a.2) (sq_nonneg (x i - x j))]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm _ (r : ℝ)] at h2
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_right ht h1
  change -(c / 2 * (r * (x ⬝ᵥ x) + r * (x ⬝ᵥ x))) ≤ _ at h2
  linarith

theorem analytic_matrix_abs_lt_lem (c : ℂ) : sym (mvpolyPolySuppDef_10 (IsMatrixCoeffMatrixEqZeroPred g (1 : ArtinGaloisNs1088 r))) = IsMatrixCoeffMatrixEqZeroPred g 1 ∧ c • IsMatrixCoeffMatrixEqZeroPred g (1 : ArtinGaloisNs1088 r) = IsMatrixCoeffMatrixEqZeroPred g (c • 1) := by
  constructor
  · exact matrix_eq_lem_2478 ((isSymm_zero.fromBlocks transpose_zero isSymm_one).submatrix _)
  · ext i j
    simp only [IsMatrixCoeffMatrixEqZeroPred, reindex_apply, Matrix.smul_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

theorem shift (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {β : ℂ → complexAnalyticDef_90 (g + r)} (hβ : AnalyticOnNhd ℂ β MatrixLinearNs4) (hm : ∀ u ∈ MatrixLinearNs4, sym (β u) ∈ absDef_574 g r) {C : ℝ}
    (hC : ∀ u ∈ MatrixLinearNs4, ∀ i j, |(matrixLinearDef_1370 (sym (β u)) i j).im| ≤ C * (1 + u.im)) : ∃ (N : ℝ) (w : complexAnalyticDef_90 (g + r)),
      AnalyticOnNhd ℂ (fun u => β u + (N * (u + I)) • w) MatrixLinearNs4 ∧ ∀ u ∈ MatrixLinearNs4, β u + (N * (u + I)) • w ∈ ArtinGaloisNs2080 (g + r) ∧
        tau_2 (sym (β u + (N * (u + I)) • w)) = tau_2 (sym (β u)) ∧ polynomial_rings_eq_lem_2610 (sym (β u + (N * (u + I)) • w)) = polynomial_rings_eq_lem_2610 (sym (β u)) := by
  refine ⟨r * C + 1, mvpolyPolySuppDef_10 (IsMatrixCoeffMatrixEqZeroPred g 1), fun u hu => (hβ u hu).add
    ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).smul analyticAt_const), fun u hu => ?_⟩
  obtain ⟨-, a1, -, a2⟩ := (abelian_heights_eq_lem_2914 g r).1 _ (hm u hu)
  rw [ArtinGaloisNs2080, Set.mem_setOf_eq, matrix_lt_lem_146, (analytic_matrix_abs_lt_lem 0).1, (analytic_matrix_abs_lt_lem _).2, a2]
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (hm u hu).2 (polynomial_rings_eq_lem_2610 (sym (β u))) _
    (a1.add (isSymm_one.smul (((r * C + 1 : ℝ) : ℂ) * (u + I))))
  refine ⟨((abelian_heights_eq_lem_2914 g r).1 _ mvpoly_poly_eq_lem_1986).2.2.1.2 ?_, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
  have h0 : 0 < u.im := hu
  rw [polynomial_rings_exists_lem_690]
  convert matrix_linear_prop_of_mvpoly_poly_lem_2 (a1.map im) (hC u hu) (t := (r * C + 1) * (1 + u.im)) (by linarith) using 1
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, add_im, smul_eq_mul]
  split_ifs
  · rw [mul_one, mul_one, im_ofReal_mul, add_im, I_im, add_comm u.im]
  · simp

theorem sqrt_le_lem_72 {u : ℂ} (hu : u ∈ MatrixLinearNs4) : 0 ≤ ackermannBound u := div_nonneg (sq_nonneg _) (le_of_lt hu)
theorem complex_analytic_eq_lem_88 {a a' : AbelianHeightsNs14 g ℚ} {b b' : MatrixLinearNs2262 g r ℚ} {c c' : MatrixLinearNs1734 r ℚ} (h : combinatorics_graph_eq_lem_20 a b c = combinatorics_graph_eq_lem_20 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, -, h3⟩ := fromBlocks_inj.1 ((reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)).injective h)
  obtain rfl := (fromCols_inj h2).2
  exact ⟨h1, rfl, sub_left_injective (fromBlocks_inj.1 h3).2.1⟩
theorem matrix_card_abs_le_lem_8 (p q : MatrixLinearNs2262 g r ℝ) : (matrixLinearDef_962 p q).IsSymm := by
  unfold Matrix.IsSymm matrixLinearDef_962
  simp only [transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem complex_analytic_exists_lem_108 : IsComplexAnalyticEqPred84 := by
  intro sqrtNormIntegralDef log_sum_prod_exists_lem abelian_heights_eq_lem_2914 core_arithmetic_eq_lem_9840 linear_recurrence_eq_lem_320 pa pb g r d e _ _ h S Γ H
  have ex : ∀ γ : Γ, ∃ (γ₀ : IsMultiplicativeSpectrumPoint g) (b : MatrixLinearNs2262 g r ℚ) (c : MatrixLinearNs1734 r ℚ), γ₀.1 = artin_galois_mem_lem_1100 γ.1.1 ∧ c.IsSymm ∧
      combinatoricsGraphDef_32 γ.1.1 = combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ γ₀) b c := fun γ => by
    obtain ⟨h1, γ₀, b, c, h2, h3⟩ := (log_sum_prod_exists_lem g r).2.2.1 γ.1 (H.prop_fld_1120 _ γ.2)
    obtain ⟨a, -, b', c', h4, h5⟩ := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).1 h1
    exact ⟨γ₀, b', c', h2, h4, h5.trans (by rw [(complex_analytic_eq_lem_88 (h5.symm.trans h3)).1]; rfl)⟩
  choose π b c e1 e2 matrix_linear_eq_lem_9940 using ex
  have sp : ∀ γ : IsMultiplicativeSpectrumPoint g, complexAnalyticDef_30 ℚ γ ∈ symplecticGroup (Fin g) ℚ := fun γ => ((sqrtNormIntegralDef g).2.1 γ).1
  have mu := fun γ δ : Γ => complex_analytic_eq_lem_88 ((matrix_linear_eq_lem_9940 (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
    ((congrArg₂ (· * ·) (matrix_linear_eq_lem_9940 γ) (matrix_linear_eq_lem_9940 δ)).trans ((((log_sum_prod_exists_lem g r).1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
  have hc : ∀ y : complexAnalyticDef_90 (g + r), sym (mvpolyPolySuppDef_10 (tau_2 (sym y))) = tau_2 (sym y) := fun y => matrix_eq_lem_2478 (matrix_inj_lt_lem_2 y)
  have law : ∀ γ : Γ, ∀ p ∈ S, tau_2 (sym (complexAnalyticDef_36 γ.1 p.2.1)) = arithmeticAction (π γ).1 (tau_2 (sym p.2.1)) ∧
      polynomial_rings_eq_lem_2610 (sym (complexAnalyticDef_36 γ.1 p.2.1)) = complexAnalyticDef_30 ℝ (π γ) * polynomial_rings_eq_lem_2610 (sym p.2.1) + submoduleMatrixMatrixDef_2 (b γ) ∧ matrixLinearDef_1370 (sym (complexAnalyticDef_36 γ.1 p.2.1)) = matrixLinearDef_1370 (sym p.2.1) +
        matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (c γ) + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 (b γ)) (complexAnalyticDef_30 ℝ (π γ) * polynomial_rings_eq_lem_2610 (sym p.2.1))) := fun γ p hp => by
    have hm := H.mem p hp
    obtain ⟨a0, a1, -⟩ := (abelian_heights_eq_lem_2914 g r).1 _ hm
    have a2 := ((abelian_heights_eq_lem_2914 g r).2.1 (tau_2 _) hm.2 (polynomial_rings_eq_lem_2610 (sym p.2.1)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← matrix_linear_eq_lem_9940, show toR (complexAnalyticDef_30 ℚ (π γ)) = complexAnalyticDef_30 ℝ (π γ) by ext i j; simp [toR, complexAnalyticDef_30]] at a2
    rw [((core_arithmetic_eq_lem_9840 _ _).2 _ ((H.polynomial_rings_iff_lem_290.mem p hp).2 _ γ.2)).2.1, (sqrtNormIntegralDef _).1, a2, (sqrtNormIntegralDef g).1]
    obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 _ (((sqrtNormIntegralDef g).2.2.2 _ (sp (π γ))).2 (tau_2 _) hm.2).1
      (complexAnalyticDef_30 ℝ (π γ) * polynomial_rings_eq_lem_2610 (sym p.2.1) + submoduleMatrixMatrixDef_2 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        ((matrix_card_abs_le_lem_8 (submoduleMatrixMatrixDef_2 (b γ)) (complexAnalyticDef_30 ℝ (π γ) * polynomial_rings_eq_lem_2610 (sym p.2.1))).smul (2 : ℝ)⁻¹)).map ofReal))
    exact ⟨polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩
  refine ⟨{ pr := fun y => mvpolyPolySuppDef_10 (tau_2 (sym y))
            π := MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ))
              ((mu γ δ).1.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm))
            matrix_linear_eq_lem_6810 := fun p hp => ⟨cont_eq_lem_54 _, show sym _ ∈ absDef_314 g from (hc _).symm ▸ (H.mem p hp).2⟩
            zmod_eq_lem_226 := fun γ p hp => congrArg mvpolyPolySuppDef_10 ((law γ p hp).1.trans (congrArg _ (hc _).symm))
            v := fun y => polynomial_rings_eq_lem_2610 (sym y)
            s₁ := fun y => (matrixLinearDef_1370 (sym y)).map re
            s₂ := fun y => (matrixLinearDef_1370 (sym y)).map im
            b := b
            c := c
            IsAbsPropPred42 := ⟨e2, fun γ δ => (mu γ δ).2.1, fun γ δ => (mu γ δ).2.2⟩
            ran := fun p hp => ?_
            law := fun γ p hp => ⟨(law γ p hp).2.1, ?_, ?_⟩
            cr := fun p hp z => ?_
            submodule_mem_lem_284 := fun β hβ => ?_ }, fun x => ⟨rfl, rfl, rfl, rfl⟩, fun γ => ⟨e1 γ, matrix_linear_eq_lem_9940 γ⟩⟩
  · obtain ⟨-, a1, a2, a3, -⟩ := pa g r _ (H.mem p hp)
    have polynomial_rings_le_lem_1128 := ((abelian_heights_eq_lem_2914 g r).1 _ (H.mem p hp)).2.1
    exact ⟨a1, a2, a3, polynomial_rings_le_lem_1128.map re, polynomial_rings_le_lem_1128.map im⟩
  · rw [(law γ p hp).2.2]; ext i j
    simp only [map_apply, matrixMatrixDef_14, Matrix.add_apply (matrixLinearDef_1370 _), add_im, ofReal_im, add_zero]
  · rw [(law γ p hp).2.2, add_assoc]; ext i j; rfl
  · rw [IsAbsExistsPred380, hc]; exact (pa g r _ (H.mem p hp)).2.2.2.2 z
  · obtain ⟨C, hC⟩ := H.submodule_mem_lem_284 β hβ
    obtain ⟨N, w, a1, a2⟩ := shift abelian_heights_eq_lem_2914 (β := fun u => (β u).2.1)
      (fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.matrix_linear_eq_lem_6810 u hu))) (fun u hu => H.mem _ (hβ.mem u hu)) hC
    obtain ⟨C', hC'⟩ := linear_recurrence_eq_lem_320 _ _ a1 fun u hu => (a2 u hu).1
    refine ⟨max C ((g + r : ℕ) * C'), fun u hu => ⟨?_, fun i j => (hC u hu i j).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg zero_le_one (le_of_lt hu)))⟩⟩
    have a3 := pb g r _ (a2 u hu).1
    rw [(a2 u hu).2.1, (a2 u hu).2.2] at a3
    rw [PolynomialRingsNs216, IsAbsExistsPred380, hc]
    refine a3.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_le_lem_72 hu)))
    rw [trace, ← Finset.sum_neg_distrib, mul_assoc]
    refine (Finset.sum_le_sum fun i _ => (neg_le_abs _).trans ((hC' u hu).2 (.inl i) (.inr i))).trans ?_
    simp

end OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
