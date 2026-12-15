import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem MatrixLinearNs2490.IsCoreArithmeticEqPred2 {L : Type} [Field L] {S : MatrixLinearNs2202 L} (E : ∀ i, SchemesCurvesNs8 L (S.K i)) (δ γ : S.CoreArithmeticNs3758) (h : γ.1 = δ.1)
    (coeff_ne_zero_of_val_lem : γ ≠ δ) (h0 : (E δ.1).deg_ne_lem = 0) (hp : ∀ ε : S.CoreArithmeticNs3758, ε.1 = δ.1 → ε ≠ δ → ε ≠ γ → 0 ≤ E ε.1 ε.2) :
    E δ.1 δ.2 + E γ.1 γ.2 ≤ 0 := by
  obtain ⟨i, P⟩ := δ
  obtain ⟨j, Q⟩ := γ
  obtain rfl : j = i := h
  rw [← h0, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {P, Q})) _ (by simp),
    ← Finset.sum_pair (f := E j) fun e : P = Q => coeff_ne_zero_of_val_lem (by rw [e])]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun R _ c => hp ⟨j, R⟩ rfl ?_ ?_ <;>
    exact fun e => c (by cases e; simp)

theorem matrix_linear_eq_lem_4706 : IsMatrixLinearEqPred222 := by
  intro PolynomialRingsNs712 K matrixLinearDef_1292 cn L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β he
  have cl := PolynomialRingsNs712.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hβ : β ∈ S.convexMeasureDef_14 := (Finset.mem_filter.1 he).1
  obtain ⟨-, matrix_linear_eq_lem_2250, sg, fr, bp, -⟩ := K.skel L S
  obtain ⟨f1, f2, -, linear_recurrence_eq_lem_836⟩ := fr β hβ ((bp hB β hβ).2 he).1
  have ln := fun γ => (K.coord L Ω F t ht X b S M hM.pre γ).2.2.2
  refine ⟨add_pos (ln β hβ).1 (ln _ f1).1, fun n hn => ?_⟩
  have key : ∀ q ∈ X.R n 0, ∀ γ : S.CoreArithmeticNs3758, M.val_le_lem_110 X n γ.1 q = 1 → (∀ x, M.Over x γ → x.suppSumProdDef 0 (q * M.gen X γ ^ n)) ∧
      M.v γ.1 (q * M.gen X γ ^ n) = 1 ∧ M.v (S.matrix_linear_eq_lem_3368 γ).1 (q * M.gen X γ ^ n) = M.val_le_lem_110 X n (S.matrix_linear_eq_lem_3368 γ).1 q ∧
      γ.2.nat_deg_exists_lem (M.red γ.1 (q * M.gen X γ ^ n)) = γ.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q γ.1 * S.gen γ ^ n) ∧
      γ.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q γ.1 * S.gen γ ^ n) = (core_arithmetic_eq_lem_300 L (M.norm_le_lem_972 X n q γ.1) + n • ((S.X γ.1).K + S.matrixLinearDef_696 γ.1)) γ.2 := by
    intro q hq γ h
    obtain ⟨a1, a2, a3, u, u0, u1, -, wittMvpolyPolyDef_84⟩ := matrixLinearDef_1292 L Ω F t ht X b S M hM.pre γ n q
    have q0 : q ≠ 0 := fun e => by simp [e, ComplexAnalyticNs64.val_le_lem_110] at h
    have abelianHeightsDef_526 : M.norm_le_lem_972 X n q γ.1 ≠ 0 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 h.le).1 h
    refine ⟨fun x hx => Or.inr ?_, a1.trans h, a2, ?_, ?_⟩
    · rw [a3 q0 x hx]
      simpa [neg_le_iff_add_nonneg] using (x.matrix_linear_iff_lem_570 q0).1 ((artin_galois_iff_lem_136 cl).1 hq x)
    · rw [wittMvpolyPolyDef_84 h.le, cl.val_eq_lem_308 _ _ _ _ _ (mul_ne_zero abelianHeightsDef_526 (zpow_ne_zero n (sg γ).1)) u0, u1, add_zero]
    · rw [cl.val_eq_lem_308 _ _ _ _ _ abelianHeightsDef_526 (zpow_ne_zero n (sg γ).1), γ.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 (sg γ).1, (sg γ).2,
        Finsupp.add_apply, supp_eq_lem cl.val_fld_6160 abelianHeightsDef_526]
      rfl
  have has_deriv_deriv_eq_lem_10 : ∀ q ∈ X.R n 0, ∀ γ ∉ S.convexMeasureDef_14, M.val_le_lem_110 X n γ.1 q = 1 →
      0 ≤ (core_arithmetic_eq_lem_300 L (M.norm_le_lem_972 X n q γ.1) + n • ((S.X γ.1).K + S.matrixLinearDef_696 γ.1)) γ.2 := fun q hq γ hγ h => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372⟩ := key q hq γ h
    rw [← linear_recurrence_eq_lem_372, ← linear_recurrence_eq_lem_844, ← γ.2.matrix_linear_iff_lem_570 ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 linear_recurrence_eq_lem_500.le).1 linear_recurrence_eq_lem_500)]
    exact (hM.value γ _ ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500.le, by rw [S.core_arithmetic_iff_lem_156.1 hγ]; exact linear_recurrence_eq_lem_500.le⟩).1
  have cc : ∀ q ∈ X.R n 0, ∀ γ ∈ S.convexMeasureDef_14, M.val_le_lem_110 X n γ.1 q = 1 →
      matrixLinearDef_900 (M.val_le_lem_110 X n (S.matrix_linear_eq_lem_3368 γ).1 q) ≤ γ.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q γ.1 * S.gen γ ^ n) * M.mvpolyPolySuppDef γ := fun q hq γ hγ h => by
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := key q hq γ h
    rw [← linear_recurrence_eq_lem_320, ← linear_recurrence_eq_lem_844]
    exact (K.val_fld_226 L Ω F t ht X b S M hM.pre γ hγ _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).1
  intro q hq h
  have q0 : q ≠ 0 := fun e => by simp [e, ComplexAnalyticNs64.val_le_lem_110] at h
  have matrixLinearDef_906 := fun i => div_ne_zero q0 (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre i).2.2)
  have v0 : ∀ i, M.val_le_lem_110 X n i q ≠ 0 := fun i => (map_ne_zero _).2 (matrixLinearDef_906 i)
  have main : matrixLinearDef_900 (M.val_le_lem_110 X n (S.log_eventually_lem_8 β).1 q) ≤ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) * M.log_card_sum_le_lem β := by
    obtain ⟨c, c0, hc⟩ := hM.combinatorics_graph_ne_zero_lem_158 (S.matrix_linear_eq_lem_3368 β).1 (matrixLinearDef_906 _)
    replace hc : M.val_le_lem_110 X n (S.matrix_linear_eq_lem_3368 β).1 (c • q) = 1 := by rwa [ComplexAnalyticNs64.val_le_lem_110, smul_div_assoc]
    have hq' := Submodule.smul_mem _ c hq
    have g1 := S.artin_galois_ne_zero_lem_92.2 f1
    have g2 := (linear_recurrence_eq_lem_836 _ g1).2 (Or.inr rfl)
    have hc' : M.val_le_lem_110 X n (S.matrix_linear_eq_lem_3368 (S.log_eventually_lem_8 β)).1 (c • q) = 1 := by rwa [g2]
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, linear_recurrence_eq_lem_844, -⟩ := key q hq β h
    obtain ⟨-, sqrtNormIntegralDef, -, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338⟩ := key _ hq' _ hc
    have e : c • q * M.gen X (S.matrix_linear_eq_lem_3368 β) ^ n = (c * (-1) ^ n) • (q * M.gen X β ^ n) := by
      rw [(K.val_fld_974 L Ω F t ht X b S M hM.pre β hβ).1, neg_eq_neg_one_mul, mul_zpow]
      simp only [Algebra.smul_def, map_mul, map_zpow₀, map_neg, map_one]
      ring
    have s1 := hM.slope β _ 1 _ (by rwa [one_smul]) (e ▸ sqrtNormIntegralDef)
    have s2 := M.core_arithmetic_le_lem_6458 cl (fun z => by simp [z] at linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_486
    rw [ComplexAnalyticNs64.card_le_of_mvpoly_poly_lem_20, s1, if_pos hβ, one_smul, ← e, linear_recurrence_eq_lem_844, core_arithmetic_le_lem_2090, core_arithmetic_le_lem_6338] at s2
    have witt_subspace_eq_lem_2272 := MatrixLinearNs2490.IsCoreArithmeticEqPred2 (fun i => core_arithmetic_eq_lem_300 L (M.norm_le_lem_972 X n (c • q) i) + n • ((S.X i).K + S.matrixLinearDef_696 i)) _ _ g2
      (fun z => f2 (S.inj_bij_eq_lem_2 z)) (by
        rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, cl.val_fld_6542 _ _ (M.norm_le_lem_972 X n _ _) ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 hc.le).1 hc),
          SchemesCurvesNs8.matrix_linear_le_lem_708, ← MatrixLinearNs2202.d,
          (hB.2 _ (S.artin_galois_ne_zero_lem_92.2 hβ)).2 (by rw [S.prop_fld_1118]; exact (Finset.mem_filter.1 he).2)]
        simp) fun ε e1 e2 matrix_linear_eq_lem_9940 => by
        simpa only [] using has_deriv_deriv_eq_lem_10 _ hq' ε (fun z => ((linear_recurrence_eq_lem_836 ε z).1 e1).elim e2 matrix_linear_eq_lem_9940) (by rwa [e1])
    have c1 := cc q hq β hβ h
    have c2 := (cc _ hq' _ g1 hc').trans (mul_le_mul_of_nonneg_right (Int.cast_le.2
      (show _ ≤ β.2.nat_deg_exists_lem (M.norm_le_lem_972 X n q β.1 * S.gen β ^ n) by rw [(key _ hq' _ hc').2.2.2.2]; linarith)) (ln _ g1).1.le)
    have matrix_linear_eq_lem_12938 := congrArg matrixLinearDef_900 hc
    rw [S.prop_fld_1118, (ln _ f1).2] at c2
    rw [core_arithmetic_le_lem_1430 hM, artin_galois_le_lem_1172 (by simpa using c0) (v0 _)] at c2 matrix_linear_eq_lem_12938
    rw [ComplexAnalyticNs64.log_card_sum_le_lem]
    linarith [matrix_linear_eq_zero_lem_146]
  refine ⟨fun P hP => Or.inr ?_, main, le_trans ?_ main⟩
  · have := has_deriv_deriv_eq_lem_10 q hq _ hP h
    rw [Finsupp.add_apply, supp_eq_lem (f := M.norm_le_lem_972 X n q _) cl.val_fld_6160 ((hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 h.le).1 h)] at this
    simpa [matrix_linear_eq_lem_2250, hP, neg_le_iff_add_nonneg] using this
  · have := (Finset.le_sup (f := fun i => M.val_le_lem_110 X n i q) (Finset.mem_univ (S.log_eventually_lem_8 β).1)).trans
      (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2.ge
    exact (log_iff_lem_6 ((pos_iff_ne_zero.2 (v0 _)).trans_le this).ne' (v0 _)).2 this

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
