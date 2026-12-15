import Proofs.WittSubspace.AllDegreesFormWittSubspaceLe
import Proofs.WittSubspace.CoreArithmeticNs6WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs6CoreArithmeticNs910Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem witt_subspace_prop_lem_320 (h_step_hyp_1610 : CoreArithmeticNs910) {n a : ℕ} (hna : n ≤ a) :
    IsCardLePred94 (polynomialRingsDef_530 n) n a (polynomialRingsDef_330 n a) := by
  rintro F _ _ T J h_le_hyp_2188 h1 hτ rfl hι matrix_eq_zero_lem_168
  have hk : 1 ≤ T.k := h_le_hyp_2188.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := (core_arithmetic_lt_lem_844 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := prime_zmod_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) h_le_hyp_2188.ne h_le_hyp_2188.dep hι hna (by omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ :=
    core_arithmetic_lt_lem_844 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  have hH : MatrixLinearNs104 T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨h_le_hyp_2188, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩
  intro M hM h_matrix_hyp_10
  have h_lt_hyp_1466 : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg core_arithmetic_exists_lem_758 h
    linarith [log_ne_zero_lem_22 M]
  have h_step_hyp_27176 : logNorm M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, norm_le_lem_540, hy⟩ := h_step_hyp_1610 F T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 matrix_eq_zero_lem_168 M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, h_step_hyp_39300, h_step_hyp_40530, hU, h_step_hyp_39358, h_eq_hyp_9184, h_le_hyp_3124, hR⟩ :=
    hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_diff_on_diff_hyp_34⟩ :=
    core_arithmetic_lt_lem_570 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, wittDef_2 p T.n τ, s.N * σ, hpq, witt_subspace_prop_lem_608 h_step_hyp_39300, hkp, h_le_hyp_13218, prop_fld_854, fun y' hy' => ?_⟩
  have h_step_hyp_10548 : ∀ v l', (q : WittSubspaceNs46 p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => witt_eq_lem_56 (h_le_hyp_2188.dep l').1 (h_le_hyp_2188.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have h_mem_hyp_2608 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_step_hyp_10548 T.o l'
    rw [hV.zero, hV.small T.o h_le_hyp_2188.zero] at h
    simpa using h
  have h_eq_hyp_3988 := core_arithmetic_prop_of_abs_zmod_lem L hH (core_arithmetic_mem_lem_792 hτ h_lt_hyp_600 hV) ξ Z w σ _ h_mem_hyp_2608 (hR _ h_step_hyp_10548)
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ ξ σ l Z w y' h_step_hyp_40530 hU h_step_hyp_39358 h_diff_on_diff_hyp_34 h_le_hyp_3124
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T h_le_hyp_2188 (20 * T.k ^ 4) (by omega) r hr
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_mem_lem_792 hτ h_lt_hyp_600 hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧ logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_le_lem_3812 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have h_lt_hyp_936 : 0 < wittSubspaceDef_712 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * wittSubspaceDef_712 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have ht := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19132 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S) (wittSubspaceDef_966 ξ Z w σ s _ f.P))
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S) (wittSubspaceDef_966 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => finrankDef_26 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => finrankDef_26 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S) (wittSubspaceDef_966 ξ Z w σ s _ (r.K T.o)))
    (finrankDef_26 p T.dep (s.N * σ) y' r.S (r.K T.o)) (wittSubspaceDef_712 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => ⟨h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.1 (by have := (matrix_linear_eq_lem_8968 f hf).2.2.2.1; rw [h_step_hyp_46938]; omega),
      h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.2.2 (by rw [h_step_hyp_46938]; show 1 + 1 ≤ _; omega)⟩)
    (h_eq_hyp_3988 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
