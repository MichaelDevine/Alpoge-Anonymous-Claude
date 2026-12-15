import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart9

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem witt_subspace_eq_lem_2322 : IsCoreArithmeticEqPred1946 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5556 val_fld_5218 A d n S b C J t Q pre
  have artin_galois_lt_lem_314 : CoreArithmeticNs216.IsExpInjAbsNePred := by
    have h := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at h; casesm* _ ∧ _; assumption
  have combinatorics_graph_eq_lem_2086 : CoreArithmeticNs216.CoreArithmeticNs714 := by
    have h := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at h; casesm* _ ∧ _; assumption
  have witt_subspace_lt_lem_182 : CoreArithmeticNs216.WittSubspaceNs528 := by
    have h := core_arithmetic_prop_lem_3032.fib; unfold CoreArithmeticNs216.IsWittSubspaceEqPred1234 at h; casesm* _ ∧ _; assumption
  have core_arithmetic_eq_lem_20306 : IsCoreArithmeticLePred224 := by
    have h := core_arithmetic_prop_lem_3032.rep; unfold IsCoreArithmeticEqPred1736 at h; casesm* _ ∧ _; assumption
  have h_step_hyp_8470 : IsCoreArithmeticEqPred430 := by
    have h := core_arithmetic_prop_lem_3032.rep; unfold IsCoreArithmeticEqPred1736 at h; casesm* _ ∧ _; assumption
  have combinatorics_graph_eq_lem_2742 : IsPrimeLePred84 := by
    have h := core_arithmetic_prop_lem_3032.coprimeDef_2; unfold IsCoreArithmeticEqPred1778 at h; casesm* _ ∧ _; assumption
  have combinatorics_graph_lt_lem_60 : IsLogPrimeSumLePred8 := by
    have h := core_arithmetic_prop_lem_3032.coprimeDef_2; unfold IsCoreArithmeticEqPred1778 at h; casesm* _ ∧ _; assumption
  have h_step_hyp_30740 : CoreArithmeticNs216.IsSumNePred4 := core_arithmetic_prop_lem_3032.core_arithmetic_eq_lem_15508
  have hpb := val_fld_5556 S b C J t Q pre
  have h_eq_hyp_6874 := val_fld_5218 S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.prop_fld_278
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have matrix_linear_prop_lem_1010 : 4000 ≤ t := hpb.1
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480]
  have val_fld_4140 : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have h_step_hyp_48724 : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
      _ ≤ t := pre.prop_fld_270
  have val_prod_le_lem_4 : t ≤ t ^ b := le_self_pow₀ core_arithmetic_eq_lem_1284 (by have := pre.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_530; omega)
  have core_arithmetic_eq_lem_17526 : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)).trans pre.prop_fld_270
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ h_step_hyp_9322
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have matrix_linear_eq_lem_4016 : (coreArithmeticDef_2936 S b J t Q).coreArithmeticDef_1504 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have h_eq_hyp_322 : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    core_arithmetic_le_lem_4100 pre.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_530 (one_le_pow₀ h_step_hyp_9322) h_step_hyp_48724 val_fld_4140 hρ (Nat.cast_nonneg _)
  have h_step_hyp_5850 : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine core_arithmetic_le_lem_4726 (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.inj_le_lem_42
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.ConvexMeasureReductionNs2 y := hc.IsMvpolyPolyCoeffEventuallyPred.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have h_lt_hyp_990 : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have h_inj_hyp_286 : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have h_abs_le_hyp_192 : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have h_le_hyp_1782 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.prop_fld_278; omega)
  obtain ⟨F⟩ := artin_galois_lt_lem_314 Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.val_fld_160 hc.ne h_inj_hyp_286 h_abs_le_hyp_192 h_le_hyp_1782 hy hc.card_eq_lem_318.1
  have h_step_hyp_7150 : ∀ u : ℕ, F.ConvexMeasureSitesNs2 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := h_lt_hyp_990 v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ h_step_hyp_9322 (by norm_num : 28 ≤ 200)).trans pre.prop_fld_270).trans
      (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
  have h_lt_hyp_160 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨h_le_hyp_1782, core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))⟩
  have h_le_hyp_4132 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    h_step_hyp_30740 F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.matrix_linear_mem_of_mvpoly_poly_lem_134 pre.core_arithmetic_le_lem_538 hc.ne hc.val_fld_160.1 hy hc.IsMvpolyPolyCoeffEventuallyPred.2 hsum hc.absDef_184 h_lt_hyp_160
      h_le_hyp_4132 hρ hc.card_eq_lem_318.2 (h_step_hyp_7150 u) (core_arithmetic_le_of_exp_lem_12 hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.abelian_heights_eq_lem_3072; change z γ + t ^ 2 ≤ z α at this; linarith
    have := exp_le_lem_510 matrix_linear_prop_lem_1010 hJ1 hpb.2.2.2.2 core_arithmetic_eq_lem_17526 hx
    linarith
  refine ⟨fun u => F.convex_measure_eq_lem_120 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := combinatorics_graph_eq_lem_2086 F S ((u : ℤ), 1) hy (h_step_hyp_7150 u)
    refine ⟨⟨hff.1, ConvexMeasureNs2026.ConvexMeasureNs836.mono hff.2.1 (le_trans h_eq_hyp_6874.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := h_step_hyp_8470 S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine core_arithmetic_eq_lem_20306 S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, matrix_linear_eq_lem_4016]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, h_le_hyp_8702, h_step_hyp_28184, h_step_hyp_26058⟩ := witt_subspace_lt_lem_182 F S hy
      (le_trans (by have := pre.prop_fld_278; omega) (Nat.le_self_pow (by norm_num) Q)) h_lt_hyp_990
    have h_le_hyp_7034 : F.witt_subspace_eq_lem_40 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have h_step_hyp_56812 := combinatorics_graph_lt_lem_60 S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_le_hyp_8702 one_pos fun s => (h_step_hyp_28184 s).trans h_le_hyp_7034
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      CoreArithmeticNs1568.matrix_linear_le_lem_668 (combinatorics_graph_eq_lem_2086 F S (0, 1) hy (h_step_hyp_7150 0)).2.1
    rw [Nat.cast_mul] at hX
    have h_step_hyp_7792 : norm_integral_eq_of_measurable_lem (F.convex_measure_eq_lem_120 (0, 1)).matrix_linear_eq_lem_3254 / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine combinatorics_graph_eq_lem_2742 S _ _ _ _ h_step_hyp_56812 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [CoreArithmeticNs3666.zero_smul']
    · have core_arithmetic_eq_lem_15176 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_step_hyp_26058 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [core_arithmetic_eq_lem_15176, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [matrix_linear_eq_lem_4016]
      exact core_arithmetic_le_lem_2950 (Nat.one_le_cast.2 hm) schemes_curves_mem_lem_272 h_step_hyp_7792 (Nat.cast_nonneg _) (h_le_hyp_8702 q) hq h_eq_hyp_322

end Arithmetic2.E.CoreArithmeticNs3364
