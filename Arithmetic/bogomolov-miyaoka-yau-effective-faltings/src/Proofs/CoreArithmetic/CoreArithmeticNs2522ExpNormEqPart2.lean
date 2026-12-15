import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix70
import Proofs.MatrixLinear.CoreArithmeticNs2522ExpNormLePart2
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphDvd

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem exp_norm_eq_lem_44 (b : CoreArithmeticStruct10 (Fin g) M) : ‖coreArithmeticDef_2526 b‖ = 1 := by
  rw [coreArithmeticDef_2526, matrix_linear_eq_lem_8152, norm_exists_lem_168]

private theorem exp_norm_eq_lem_6 (b : MatrixStruct42 (Fin g)) (l : Fin g → ℤ) :
    ‖wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ P.2)) * term P.1 b l‖ =
    Real.exp (-(Real.pi * sumDef_88 P fun i => l i + b.1 i)) := by
  rw [norm_mul, exp_norm_eq_lem_48, diff_exp_norm_eq_lem, ← Real.exp_add, sumDef_88, matrixMatrixDef_162]
  simp [IsIdealCardAbsExistsPred, dotProduct, im_sum, mul_add, add_comm]

private theorem exp_norm_abs_le_lem_4 (e : Bool) (x : Fin g → ℝ) (t : PolynomialRingsStruct196 g) :
    ‖matrixAbsDef_4 e (matrixDef_856 x) t‖ ≤ Real.exp (2 * ∑ i, |x i|) := by
  have h0 : 0 ≤ ∑ i, |x i| := by positivity
  have h1 : 1 ≤ Real.exp (∑ i, |x i|) := Real.one_le_exp h0
  have h2 (j) : ‖matrixDef_856 x j‖ ≤ Real.exp (∑ i, |x i|) := abs_sum_le_lem_190 (some j) x
  rw [two_mul, Real.exp_add]
  rcases t with (e' | j) | p
  · simp only [matrixAbsDef_4]
    split_ifs
    · simpa using one_le_mul_of_one_le_of_one_le h1 h1
    · rw [norm_zero]
      positivity
  · simp only [matrixAbsDef_4]
    split_ifs
    · exact (h2 j).trans (le_mul_of_one_le_right (by positivity) h1)
    · rw [norm_zero]
      positivity
  · exact (norm_mul_le _ _).trans (mul_le_mul (h2 _) (h2 _) (norm_nonneg _) (by positivity))

private theorem MatrixLinearNs1794.exp_norm_le_lem_114 {R : ℕ} (hM : M ≠ 0) (hR : R ≠ 0) (h : MatrixLinearNs1794 M R P)
    (e : Bool)
    (b : CoreArithmeticStruct10 (Fin g) M) (t : PolynomialRingsStruct196 g) :
    ‖matrixDef_430 e P.1 P.2 (matrixDef_680 b) t‖ ≤ Real.exp ((g + 4) * R) * 4 ^ g := by
  obtain ⟨h1, h2⟩ := exp_card_abs_le_lem_4 (matrixDef_680 b).1
  rw [Fintype.card_fin] at h2
  refine (tsum_of_norm_bounded (h1.hasSum.mul_left (Real.exp ((g + 4) * R))) fun l => ?_).trans (by
    gcongr)
  have abelianHeightsDef_526 : (0 : ℝ) < R := by positivity
  have k := h.le fun i => M * l i + (b.1 i : ℕ)
  have e1 (i) : ((M * l i + (b.1 i : ℕ) : ℤ) : ℝ) / M = l i + (matrixDef_680 b).1 i := by
    simp only [matrixDef_680]
    push_cast
    field_simp
  have e2 : IsIdealCardAbsExistsPred (matrixDef_680 b) l = matrixDef_856 fun i =>
    l i + (matrixDef_680 b).1 i := by
    funext i
    simp [IsIdealCardAbsExistsPred, matrixDef_856]
  rw [norm_mul, exp_norm_eq_lem_6, e2]
  refine (mul_le_mul_of_nonneg_right (exp_norm_abs_le_lem_4 e _ t) (by positivity)).trans ?_
  simp only [e1] at k
  simp only [add_comm ((matrixDef_680 b).1 _)]
  have h3 : 3 * ∑ i, |l i + (matrixDef_680 b).1 i| ≤ 3 * ((∑ i,
    (l i + (matrixDef_680 b).1 i) ^ 2) / R) + g * R := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, show (g : ℝ) * R = ∑ _ : Fin g, (R : ℝ) by
      simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ abelianHeightsDef_526]
    nlinarith [sq_nonneg (2 * |l i + (matrixDef_680 b).1 i| - R)]
  have h4 : 0 ≤ (∑ i, (l i + (matrixDef_680 b).1 i) ^ 2) / R := by positivity
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left k Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le h4,
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le abelianHeightsDef_526.le]

theorem norm_le_lem_1174 (g : ℕ) (hM : M ≠ 0) {R : ℕ} (hR : R ≠ 0) :
    ∀ P : MatrixStruct36 g, ComplexAnalyticNs12 P.1 →
    MatrixLinearNs1794 M R P → ∀ r t, ‖derivAbsDef_20 M P r t‖ ≤ (3 ^ ((g + 4) * R) * 4 ^ g : ℕ) := by
  refine fun P hP h r t => le_trans (b := Real.exp ((g + 4) * R) * 4 ^ g) ?_ ?_
  swap
  · rw [show ((g + 4) * R : ℝ) = ((g + 4) * R : ℕ) by push_cast; ring, ← Real.exp_one_pow]
    push_cast
    gcongr
    exact Real.exp_one_lt_three.le
  cases r with
  | inl b =>
    rw [matrix_linear_eq_lem_1226 hP, Pi.smul_apply, norm_smul, exp_norm_eq_lem_44, one_mul]
    refine MatrixLinearNs1794.exp_norm_le_lem_114 (P := (P.1, 0)) hM hR ⟨h.val_fld_1818, fun l => ?_⟩ _ _ _
    have := h.val_fld_1818 fun i => l i / M
    simp only [sumDef_88, matrixMatrixDef_162, Pi.zero_apply, zero_im, mul_zero, Finset.sum_const_zero,
      add_zero, sq]
    rw [one_div_mul_eq_div] at this
    exact (sub_le_self _ R.cast_nonneg).trans this
  | inr b =>
    rw [matrix_linear_eq_lem_2634 hP, Pi.smul_apply, norm_smul, exp_norm_eq_lem_44, one_mul]
    exact h.exp_norm_le_lem_114 hM hR _ _ _

private theorem core_arithmetic_eq_lem_4904 (h : ComplexAnalyticNs12 Ω) (a c : MatrixStruct42 (Fin g))
    (j : Option (Fin g)) : wittSubspaceDef_304 (wittSubspaceDef_82 c a) * matrixSumMatrixDef_26 Ω (a + c) j =
    wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a) * (j.elim 0 (fun i =>
      matrixDef_430 true Ω (matrixDef_640 Ω a) c (.inl (.inr i))) +
      j.elim 1 (matrixDef_856 a.1) * matrixDef_430 true Ω (matrixDef_640 Ω a) c (.inl (.inl true))) := by
  have hs t := (norm_eq_lem_302 h.2 true (matrixDef_640 Ω a) c t).of_norm
  rw [sum_eq_lem_1990, ← tsum_mul_left]
  simp only [mul_left_comm (wittSubspaceDef_304 (wittSubspaceDef_82 c a)), matrix_linear_eq_lem_12612 h.1,
    mul_left_comm _ (wittSubspaceDef_304 (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)), tsum_mul_left]
  congr 1
  cases j with
  | none => simp [matrixDef_430, matrixAbsDef_4]
  | some i =>
    simp only [Option.elim_some, matrixDef_430]
    rw [← tsum_mul_left, ← (hs _).tsum_add ((hs _).mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [matrixAbsDef_4, IsIdealCardAbsExistsPred, matrixDef_856, Prod.fst_add, Pi.add_apply, ofReal_add,
      ite_true]
    ring

private theorem sum_eq_lem_1484 (h : ComplexAnalyticNs12 P.1) (b : CoreArithmeticStruct10 (Fin g) M) :
    matrixDef_362 M P.1 P.2 b = coreArithmeticDef_2526 b * matrixDef_430 true P.1 P.2 (matrixDef_680 b)
      (.inl (.inl true)) :=
  congrFun (matrix_linear_eq_lem_2634 h b) (.inl (.inl true))

private theorem sum_eq_lem_2024 (h : Ω.IsSymm) (a : MatrixStruct42 (Fin g)) (x : Fin g → ℝ) :
    (matrixMatrixDef_162 Ω fun i => a.1 i + x i) = matrixMatrixDef_162 Ω a.1 + sumDef_88 (Ω, matrixDef_640 Ω a) x := by
  have e (i) : (matrixDef_640 Ω a i).im = (Ω.map im *ᵥ a.1) i := by
    simp [matrixDef_640, matrixDef_856, mulVec, dotProduct, im_sum]
  have s : a.1 ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ a.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  change matrixMatrixDef_162 Ω (a.1 + x) = _
  simp only [sumDef_88, matrixMatrixDef_162, e, mulVec_add, add_dotProduct, dotProduct_add, s]
  rw [two_mul, ← dotProduct]
  ring

private theorem CoreArithmeticNs3140.abs_sum_le_lem_196 (h : CoreArithmeticNs3140 M P) (hM : coreArithmeticDef_1530 g ≤ M)
    (n : Fin g → ℤ) :
    (2 * g + 2) * ∑ i, |(n i : ℝ)| ≤ sumDef_88 P fun i => M * n i := by
  have f1 : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have m : 16 * ((g + 2) * (g + 1).factorial : ℝ) ≤ M := by
    have : 2 ^ 4 ≤ 2 ^ (g + 4) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 4 g)
    exact_mod_cast (Nat.mul_le_mul_right _ this).trans hM
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := g.cast_nonneg
  have log_sum_prod_exists_lem : (2 : ℝ) ≤ M := by nlinarith
  have k := h.nonneg n
  have e (c : ℝ) : (sumDef_88 P fun i => c * n i) =
      c ^ 2 * matrixMatrixDef_162 P.1 (fun i => n i) + 2 * (c * ∑ i, n i * (P.2 i).im) := by
    change sumDef_88 P (c • fun i => (n i : ℝ)) = _
    simp only [sumDef_88, matrixMatrixDef_162, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Pi.smul_apply, mul_assoc,
      ← Finset.mul_sum, sq]
  simp only [div_eq_inv_mul, e] at k ⊢
  have a := h.reduced.InjSurjStruct fun i => n i
  have b : ∑ i, |(n i : ℝ)| ≤ ∑ i, (n i : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
    exact_mod_cast (Int.le_self_sq _).trans (sq_abs _).le
  have s : 0 ≤ ∑ i, |(n i : ℝ)| := by positivity
  push_cast at a
  generalize matrixMatrixDef_162 P.1 (fun i => n i) = y at k a ⊢
  have sumDef_200 : 0 ≤ y := nonneg_of_mul_nonneg_right (s.trans (b.trans a)) (by positivity)
  have linear_recurrence_eq_lem_500 := mul_nonneg (sq_nonneg (M : ℝ)) k
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by
    positivity), one_pow, one_mul, mul_left_comm, sq,
    mul_assoc, mul_inv_cancel_left₀ (by positivity)] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left (b.trans a) (show (0 : ℝ) ≤ 2 * g + 2 by positivity)
  have linear_recurrence_eq_lem_844 : (2 * g + 2) * (2 * (g + 1).factorial) ≤ (M : ℝ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_844 sumDef_200]

theorem CoreArithmeticNs3140.norm_exists_lem_194 (h : CoreArithmeticNs3140 M P) (hM : coreArithmeticDef_1530 g ≤ M) :
    ∃ b, 1 / 2 ≤ ‖matrixDef_362 M P.1 P.2 b‖ := by
  obtain ⟨Ω, z⟩ := P
  have h_step_hyp_61992 : ComplexAnalyticNs12 Ω := h.reduced.absDef_314
  have prop_fld_1538 : M ≠ 0 := ((show 0 < coreArithmeticDef_1530 g by unfold coreArithmeticDef_1530; positivity).trans_le hM).ne'
  obtain ⟨E, hE⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  obtain ⟨a, rfl⟩ : ∃ a, matrixDef_640 Ω a = z := hE ▸ E.surjective z
  have := NeZero.mk prop_fld_1538
  obtain ⟨b, hb⟩ :=
    Finite.exists_max fun b : CoreArithmeticStruct10 (Fin g) M => ‖matrixDef_362 M Ω (matrixDef_640 Ω a) b‖
  refine ⟨b, ?_⟩
  obtain ⟨u, u1, hu⟩ := matrix_norm_sum_le_lem_4 prop_fld_1538 a 0
  have one : ConvexMeasureNs1542 fun _ : Fin g → ℝ => 1 := abs_sum_le_lem_190 none
  have e := hu Ω _ _ h.reduced.InjSurjStruct one
  have hs := h.reduced.InjSurjStruct.log_prime_abs_le_lem one prop_fld_1538 a.2 a.1
  simp only [matrixSumMatrixDef_6, Pi.zero_apply, Int.cast_zero, zero_div, add_zero, one_mul] at e hs
  set G := Real.exp (-(Real.pi * matrixMatrixDef_162 Ω a.1)) with hG
  have MatrixLinearNs1222 : 0 < G := Real.exp_pos _
  have up (c : CoreArithmeticStruct10 (Fin g) M) :
    ‖matrixMatrixDef_18 Ω (a + matrixDef_680 c) fun _ =>
    1‖ = G * ‖matrixDef_362 M Ω (matrixDef_640 Ω a) c‖ := by
    have k := congrArg norm (core_arithmetic_eq_lem_4904 h_step_hyp_61992 a (matrixDef_680 c) none)
    rw [matrix_linear_eq_lem_3208, norm_mul, norm_exists_lem_168, one_mul] at k
    rw [sum_eq_lem_1484 (P := (Ω, matrixDef_640 Ω a)) h_step_hyp_61992, norm_mul, exp_norm_eq_lem_44, one_mul]
    refine k.trans ?_
    simp [diff_exp_norm_eq_lem, hG, matrixDef_640, matrixMatrixDef_162, matrixDef_856, dotProduct, mulVec, im_sum]
  have core_arithmetic_eq_lem_20322 : ‖∑' n :
    Fin g → ℤ, matrixMatrixDef_96 Ω a.2 fun i =>
    a.1 i + M * n i‖ ≤ G * ‖matrixDef_362 M Ω (matrixDef_640 Ω a) b‖ := by
    rw [← e]
    refine (norm_sum_le_of_le _ fun c _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((up c).trans_le (mul_le_mul_of_nonneg_left (hb c) MatrixLinearNs1222.le)) (norm_nonneg _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) u1
  obtain ⟨h1, h2⟩ := exp_card_abs_le_lem_4 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at h1 h2
  have wittMvpolyPolyDef_84 := tsum_of_norm_bounded (h1.hasSum.mul_left (G * Real.exp (-(2 * g + 1))))
    (f := fun n => if n = 0 then 0 else matrixMatrixDef_96 Ω a.2 fun i => a.1 i + M * n i) fun n => by
      split_ifs with hn
      · rw [norm_zero]
        positivity
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
      have linear_recurrence_eq_lem_486 : 1 ≤ ∑ i, |(n i : ℝ)| := le_trans (by exact_mod_cast Int.one_le_abs hi)
        (Finset.single_le_sum (fun j _ => abs_nonneg (n j : ℝ)) (Finset.mem_univ i))
      have linear_recurrence_eq_lem_500 := h.abs_sum_le_lem_196 hM n
      have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (show (0 : ℝ) ≤ 2 * g + 1 by positivity)
      rw [exp_norm_eq_lem_10, sum_eq_lem_2024 h_step_hyp_61992.1, hG, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
        (le_trans (by positivity) linear_recurrence_eq_lem_500)]
  have u4 : Real.exp (-(2 * g + 1)) * 4 ^ g ≤ 1 / 2 := by
    have k : (2 : ℝ) ^ (2 * g + 1) ≤ Real.exp 1 ^ (2 * g + 1) :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    rw [Real.exp_one_pow, pow_succ, pow_mul] at k
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    norm_num at k ⊢
    linarith
  rw [hs.tsum_eq_add_tsum_ite 0] at core_arithmetic_eq_lem_20322
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at core_arithmetic_eq_lem_20322
  have h_lt_hyp_1872 := (norm_le_add_norm_add _ _).trans (add_le_add core_arithmetic_eq_lem_20322 (wittMvpolyPolyDef_84.trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))))
  rw [exp_norm_eq_lem_10, ← hG, mul_assoc] at h_lt_hyp_1872
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left u4 MatrixLinearNs1222.le]) MatrixLinearNs1222

theorem CombinatoricsGraphNs10.core_arithmetic_eq_zero_of_has_deriv_lem (h : CombinatoricsGraphNs10 P.1) (hM : coreArithmeticDef_1530 g ≤ M)
    (hQ : Q.1.IsSymm) {c d : ℂ}
    (hc : ∀ b, HasDerivAt (fun t : ℂ => derivAbsDef_14 M (P + t • Q) (.inl b))
      (c * derivAbsDef_14 M P (.inl b)) 0)
    (hd : ∀ b, HasDerivAt (fun t : ℂ => derivAbsDef_14 M (P + t • Q) (.inr b))
      (d * derivAbsDef_14 M P (.inr b)) 0) :
    Q = 0 := by
  obtain ⟨Ω, z⟩ := P
  obtain ⟨D, w⟩ := Q
  have h_step_hyp_61992 : ComplexAnalyticNs12 Ω := h.absDef_314
  have phase (b : CoreArithmeticStruct10 (Fin g) M) : coreArithmeticDef_2526 b ≠ 0 := matrix_linear_ne_zero_lem_250 _
  obtain rfl : D = 0 := h.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hM hQ (c := c) fun b => by
    have k : HasDerivAt (fun t : ℂ => matrixDef_668 M (Ω + t • D) b) (c * matrixDef_668 M Ω b) 0 :=
      hc b
    simp only [fun t : ℂ => core_arithmetic_eq_lem_9660 (h_step_hyp_61992.1.add (hQ.smul t)) b,
      core_arithmetic_eq_lem_9660 h_step_hyp_61992.1] at k
    simpa only [mul_left_comm c, inv_mul_cancel_left₀ (phase b)] using k.const_mul (coreArithmeticDef_2526 b)⁻¹
  obtain ⟨E, hE⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
  obtain ⟨a, rfl⟩ : ∃ a, matrixDef_640 Ω a = z := hE ▸ E.surjective z
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := h.exp_norm_le_lem_8 hM a
  have hW : (detMatrixDef Ω fun i => a + matrixDef_680 (J i)) ≠ 0 := fun e => by
    rw [e, norm_zero, mul_zero] at matrix_eq_zero_lem_168
    exact matrix_eq_zero_lem_168.not_gt (Real.exp_pos _)
  have zero := eq_zero_of_mulVec_eq_zero hW (v := fun j =>
    j.elim (-(d / (2 * Real.pi * I) + matrixDef_856 a.1 ⬝ᵥ w)) w)
    (funext fun i => mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 (wittSubspaceDef_82 (matrixDef_680 (J i)) a))
      <| by
      have k := hd (J i)
      simp only [derivAbsDef_14, Sum.elim_inr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero,
        add_zero] at k
      have e := k.unique (has_deriv_sum_eq_lem_12 (P := (Ω, matrixDef_640 Ω a)) h_step_hyp_61992 (J i) w)
      simp only [sum_eq_lem_1484 (P := (Ω, matrixDef_640 Ω a)) h_step_hyp_61992,
        matrix_linear_eq_lem_2634 (P := (Ω, matrixDef_640 Ω a)) h_step_hyp_61992, Pi.smul_apply,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ (coreArithmeticDef_2526 (J i)),
          mul_right_inj' (phase _)] at e
      rw [mulVec, dotProduct, Finset.mul_sum]
      simp only [of_apply, ← mul_assoc, core_arithmetic_eq_lem_4904 h_step_hyp_61992]
      simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_option, Option.elim_none,
        Option.elim_some, add_mul,
        Finset.sum_add_distrib, mul_left_comm (matrixDef_856 a.1 _), Pi.zero_apply, mul_zero]
      refine mul_eq_zero_of_right _ ?_
      rw [dotProduct]
      field_simp
      linear_combination -e)
  exact Prod.ext rfl (funext fun j => congrFun zero (some j))

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

theorem CoreArithmeticNs3920.mvpoly_poly_eq_lem : CoreArithmeticNs3920 1 (1 : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) := by
  exact ⟨0, 1, 0, 1, by rw [fromBlocks_one, fromBlocks_one], by simp, by simp⟩

theorem CoreArithmeticNs3920.mul {c d : ℂ} {A B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ}
    (hA : CoreArithmeticNs3920 c A)
    (hB : CoreArithmeticNs3920 d B) : CoreArithmeticNs3920 (c * d) (A * B) := by
  obtain ⟨X, A, Y, Z, rfl, hA, IsConvexMeasureExistsPred82⟩ := hA
  obtain ⟨X', A', Y', Z', rfl, hA', hZ'⟩ := hB
  refine ⟨X' + X * A', A * A', fromBlocks 1 X 0 A * Y' + Y * Z', Z * Z', ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rfl
  · rw [det_mul, mul_pow, mul_pow, hA, hA']
  · rw [det_mul, mul_pow, mul_pow, IsConvexMeasureExistsPred82, hZ']

private theorem sum_eq_of_matrix_lem_50 (h : ComplexAnalyticNs12 Ω) (e : Bool) (z : Fin g →
    ℂ) (b : MatrixStruct42 (Fin g))
    (B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ) (t : PolynomialRingsStruct196 g) :
      (matrixDef_430 e Ω z b ᵥ* B) t =
      ∑' l, (matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) ᵥ* B) t *
        (wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ z)) * term Ω b l) := by
  rw [vecMul, dotProduct]
  simp only [matrixDef_430, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun s _ =>
    (norm_eq_lem_302 h.2 e z b s).of_norm.mul_right _]
  refine tsum_congr fun l => ?_
  change _ = (∑ s, matrixAbsDef_4 e (IsIdealCardAbsExistsPred b l) s * B s t) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => mul_right_comm _ _ _

theorem matrix_exists_lem_140 (h : ComplexAnalyticNs12 Ω) (z : Fin g → ℂ) (a : MatrixStruct42 (Fin g)) :
    ∃ (d : ℂ) (B : Matrix _ _ ℂ), d ≠ 0 ∧
    CoreArithmeticNs3920 1 B ∧ ∀ b, matrixDef_430 false Ω 0 b = matrixDef_430 false Ω 0 b ᵥ* B ∧
      matrixDef_430 true Ω (z + matrixDef_640 Ω a) b = (d * wittSubspaceDef_304 (wittSubspaceDef_82 b a)) • matrixDef_430 true
        Ω z (a + b) ᵥ* B := by
  let α := matrixDef_856 a.1
  let B : Matrix (PolynomialRingsStruct196 g) (PolynomialRingsStruct196 g) ℂ := fromBlocks
    (fromBlocks 1 (of fun e j => if e then -α j else 0) 0 1)
    (of fun r p => r.elim (fun e => if e then α p.1.1 * α p.1.2 else 0) fun j =>
      -(if j = p.1.1 then α p.1.2 else 0) - if j = p.1.2 then α p.1.1 else 0) 0 1
  have h₁ : ∀ x, matrixAbsDef_4 false x ᵥ* B = matrixAbsDef_4 false x := fun x => by
    funext t
    rcases t with (_ | _) | j | p <;> simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply]
  have h₂ : ∀ x, matrixAbsDef_4 true (α + x) ᵥ* B = matrixAbsDef_4 true x := fun x => by
    funext t
    rcases t with (e | j) | p
    · cases e <;> simp [B, vecMul, dotProduct, matrixAbsDef_4]
    · simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply]
    · simp [B, vecMul, dotProduct, matrixAbsDef_4, one_apply, mul_sub]
      ring
  refine ⟨wittSubspaceDef_304 (-(α ⬝ᵥ matrixDef_640 Ω a) - 2 * (α ⬝ᵥ z)), B, matrix_linear_ne_zero_lem_250 _, ⟨_, _, _, _, rfl, by
    simp, by simp⟩,
    fun b => ⟨funext fun t => ?_, funext fun t => ?_⟩⟩
  · simp only [sum_eq_of_matrix_lem_50 h, h₁, matrixDef_430]
  · rw [Pi.smul_apply, sum_eq_of_matrix_lem_50 h, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have e₁ : IsIdealCardAbsExistsPred (a + b) l = α + IsIdealCardAbsExistsPred b l :=
      funext fun i => by simp [IsIdealCardAbsExistsPred, matrixDef_856, α]; ring
    have e₂ : wittSubspaceDef_304 (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ (z + matrixDef_640 Ω a))) = wittSubspaceDef_304
      (-(α ⬝ᵥ matrixDef_640 Ω a) - 2 * (α ⬝ᵥ z)) *
        wittSubspaceDef_304 (2 * ((α + IsIdealCardAbsExistsPred b l) ⬝ᵥ z)) * (wittSubspaceDef_304 (α ⬝ᵥ matrixDef_640 Ω a) * wittSubspaceDef_304
          (2 * (IsIdealCardAbsExistsPred b l ⬝ᵥ matrixDef_640 Ω a))) := by
      simp only [← matrix_linear_eq_lem_13108, add_dotProduct, dotProduct_add]
      congr 1
      ring
    rw [e₁, h₂, e₂]
    linear_combination (-(matrixAbsDef_4 true (IsIdealCardAbsExistsPred b l) t * wittSubspaceDef_304 (-(α ⬝ᵥ matrixDef_640 Ω a) - 2 *
      (α ⬝ᵥ z)) *
      wittSubspaceDef_304 (2 * ((α + IsIdealCardAbsExistsPred b l) ⬝ᵥ z)))) * matrix_linear_eq_lem_12612 h.1 b a l

theorem CoreArithmeticNs194.MatrixLinearNs1850.core_arithmetic_exists_of_matrix_lem_10 {W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}
    (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω) (hW : ComplexAnalyticNs12 W) :
      ∃ B, CoreArithmeticNs3920 κ B ∧ ∀ e c, matrixDef_430 e Ω 0 c =
      (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • matrixDef_430 e W 0
        (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨Z, IsConvexMeasureExistsPred82, hq⟩ := combinatorics_graph_prop_of_matrix_det_lem_4 A
  choose δ hδ using h.sum_exists_lem_174 h_step_hyp_61992 hW hper
  refine ⟨_, ⟨0, A, of fun r p => r.elim (fun _ => δ p.1.1 p.1.2) fun _ => 0, Z, rfl, hA, ?_⟩,
    fun e c => funext fun t => ?_⟩
  · rw [IsConvexMeasureExistsPred82, pow_right_comm, hA, pow_mul]
  have null : ∀ {U : Matrix (Fin g) (Fin g) ℂ}, ComplexAnalyticNs12 U → ∀ b, ∑' l,
    term U b l = matrixDef_518 U b := fun hU b => by
    simp [← witt_subspace_eq_lem_2744 hU.1, sum_eq_lem_1990]
  rw [Pi.smul_apply, smul_eq_mul]
  rcases t with (e' | j) | p
  · cases e <;> cases e' <;>
      simp [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4, matrix_linear_ne_zero_lem_794, null h_step_hyp_61992, null hW, h.2.2 c,
        complex_analytic_prop_lem_48, mul_assoc]
  · cases e
    · simp [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4]
    · simpa [vecMul, dotProduct, matrixDef_430, matrixAbsDef_4, matrix_linear_ne_zero_lem_794,
        sum_eq_lem_1990] using h.sum_eq_lem_260 h_step_hyp_61992 hW hper c j
  · have s₁ := (norm_eq_lem_406 hW.2 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) []).of_norm.mul_left
      (δ p.1.1 p.1.2)
    have s₂ := summable_sum (s := Finset.univ) fun (q : matrixDef_580 g) _ =>
      (norm_eq_lem_406 hW.2 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) [q.1.1, q.1.2]).of_norm.mul_left
        (Z q p)
    have e₁ := hδ p.1.1 p.1.2 c _ rfl
    rw [← null hW, mul_comm _ (δ _ _), ← tsum_mul_left, ← Summable.tsum_add (by simpa using s₁)
      (s₂.congr fun l => by
        rw [hq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by
          simp only [List.map, List.prod_cons, List.prod_nil]; ring)] at e₁
    rw [sum_eq_of_matrix_lem_50 hW]
    simp only [matrixDef_430, matrixAbsDef_4, dotProduct_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul, e₁,
      ← add_mul, hq]
    congr 1
    refine tsum_congr fun l => ?_
    cases e <;> simp [vecMul, dotProduct, matrixAbsDef_4]

end CoreArithmeticNs2522

end
