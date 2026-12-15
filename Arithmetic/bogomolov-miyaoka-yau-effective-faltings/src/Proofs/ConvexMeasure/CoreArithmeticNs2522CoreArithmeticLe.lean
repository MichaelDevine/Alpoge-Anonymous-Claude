import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart4
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphDvd

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem core_arithmetic_le_lem_2936 : IsMatrixNormNeZeroPred := by
  intro g R Ω hR h a j
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR.bot_lt
  obtain ⟨s, b⟩ := exp_card_abs_le_lem_6 (t := 2 / R) (by positivity) a.1
  refine (tsum_of_norm_bounded (s.mul_left (R * Real.exp g)).hasSum fun l => ?_).trans ?_
  · change ‖j.elim 1 (IsIdealCardAbsExistsPred a l) * term Ω a l‖ ≤ _
    have q := h fun i => l i + a.1 i
    have e : ∀ i, IsIdealCardAbsExistsPred a l i = ((l i + a.1 i : ℝ) : ℂ) := fun i => by simp [IsIdealCardAbsExistsPred]
    simp only [add_comm (a.1 _)]
    rw [norm_mul, exp_norm_eq_lem_48]
    obtain ⟨x, hx⟩ : ∃ x : Fin g → ℝ, ∀ i, l i + a.1 i = x i := ⟨_, fun _ => rfl⟩
    simp only [hx] at q e ⊢
    have n : 0 ≤ 1 / R * ∑ i, |x i| := by positivity
    have w : ‖j.elim 1 (IsIdealCardAbsExistsPred a l)‖ ≤ R * Real.exp (1 / R * ∑ i, |x i|) := by
      cases j with
      | none => exact norm_one.trans_le (one_le_mul_of_one_le_of_one_le ArtinGaloisNs1956 (Real.one_le_exp n))
      | some i =>
        rw [Option.elim_some, e, norm_real, Real.norm_eq_abs, ← inv_mul_le_iff₀ (by
          positivity), inv_eq_one_div]
        refine .trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
        gcongr
        exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ i)
    have d : ∑ i, |x i| - g * (1 / 4) ≤ x ⬝ᵥ x := by
      simpa [dotProduct] using Finset.sum_le_sum (s := .univ) fun i _ =>
        show |x i| - 1 / 4 ≤ x i * x i by
        nlinarith [sq_nonneg (|x i| - 1 / 2), abs_mul_abs_self (x i)]
    have z : 0 ≤ 1 / R * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have u : 1 / R * (g : ℝ) ≤ g :=
      mul_le_of_le_one_left g.cast_nonneg (div_le_one_of_le₀ ArtinGaloisNs1956 (by positivity))
    refine (mul_le_mul_of_nonneg_right w (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, div_eq_mul_one_div 2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left d (by
      positivity : (0 : ℝ) ≤ 1 / R), g.cast_nonneg (α := ℝ),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (z.trans q)]
  · rw [tsum_mul_left, pow_succ']
    rw [div_div_cancel₀ two_ne_zero, Fintype.card_fin] at b
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [← Real.exp_one_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity)
      (by nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]) g) (by positivity) (by positivity)

theorem CombinatoricsGraphNs10.exp_norm_le_lem_14 (h : CombinatoricsGraphNs10 Ω) {a : MatrixStruct42 (Fin g)}
    (ha : CoreArithmeticNs22 2 a (core_arithmetic_eq_lem_118 4 (1, 0))) :
    ‖matrixDef_518 Ω a‖ ≤ 12 ^ (2 * (g + 1).factorial * g) *
      Real.exp (-(Real.pi / (32 * (g + 1).factorial) * matrixSumMatrixDef_2 Ω)) := by
  obtain ⟨k, hk⟩ := ha
  have := h.InjSurjStruct.exp_norm_abs_le_lem_20 (abs_sum_le_lem_190 none) a fun l => h.combinatorics_graph_le_of_abs_lem_26 fun i => by
    have e := congrFun (congrArg Prod.fst hk) i
    simp only [core_arithmetic_eq_lem_118, wittSubspaceDef_170, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.one_apply,
      Int.cast_one, Nat.cast_ofNat] at e
    rcases le_or_gt 0 (k.1 i + 2 * l i) with c | c
    · have : (0 : ℝ) ≤ k.1 i + 2 * l i := by exact_mod_cast c
      exact le_abs.2 (.inl (by linarith))
    · have : (k.1 i + 2 * l i : ℝ) + 1 ≤ 0 := by exact_mod_cast c
      exact le_abs.2 (.inr (by linarith))
  rw [← matrix_linear_eq_lem_3208, witt_subspace_eq_lem_2744 h.symm, Fintype.card_fin] at this
  convert this using 4
  ring

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem convex_measure_le_of_norm_lem_10 (h : ComplexAnalyticNs12 Ω) {t : ℝ} (k : ∀ a,
    ‖matrixDef_518 Ω a‖ ≤ t) :
    1 ≤ t := by
  have e := complex_analytic_eq_lem_238 h 0
  have z : torusFourierDef_2 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [torusFourierDef_2]
  simp only [integralDef_26, torus_fourier_eq_zero_lem_6, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, matrix_linear_ne_zero_lem_794, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := IsAbsMemPred46 0) (f := fun x =>
    matrixDef_518 Ω (0, x))
    (by simp [integral_eq_zero_lem_6]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, integral_eq_zero_lem_6] using this

private theorem norm_le_lem_214 (h : ComplexAnalyticNs12 Ω) :
    ∃ t : ℝ, ∀ a, ‖matrixDef_518 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := convex_measure_le_lem_4236 h.2
  simp only [← witt_subspace_eq_lem_2744 h.1, matrix_linear_eq_lem_3208]
  exact ⟨_, fun a => k.exp_norm_abs_le_lem_20 (abs_sum_le_lem_190 none) a (m := 0) fun l => by
    simpa [matrixMatrixDef_162] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem matrix_linear_prop_of_matrix_lem_118 (h : ComplexAnalyticNs12 Ω) :
    ∃ W, ReflTransGen CoreArithmeticNs24 Ω W ∧ ComplexAnalyticNs12 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    MatrixLinearNs2778 (W.map im) ∧ ∀ c, ∃ a, ‖matrixDef_518 W c‖ = ‖matrixDef_518 Ω a‖ := by
  obtain ⟨U, hU⟩ := matrix_linear_prop_of_matrix_lem_246 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := CoreArithmeticNs24.rotate Ω _ u
  have n₁ := norm_exists_of_matrix_det_lem h _ u
  have e : matrixMatrixDef_124 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [matrixMatrixDef_124, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map
    (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.absDef_314 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := CoreArithmeticNs24.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.absDef_314 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := norm_exists_of_matrix_lem_2 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem witt_subspace_prop_of_prime_spectrum_ideal_lem (h : ComplexAnalyticNs12 Ω) : ∃ W, CombinatoricsGraphNs10 W ∧ ReflTransGen CoreArithmeticNs24 Ω W := by
  obtain ⟨t, ht⟩ := norm_le_lem_214 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖matrixDef_518 Ω a‖ ^ 4 ≤ 2 ^ k :=
    fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := convex_measure_le_of_norm_lem_10 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, matrix_linear_eq_lem_4016, n⟩ := matrix_linear_prop_of_matrix_lem_118 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, matrix_linear_eq_lem_4016⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((CoreArithmeticNs24.invert W i).absDef_314 hW) fun c => by
      obtain ⟨a, ha⟩ := norm_exists_lem_8 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), matrix_linear_lt_lem_98 hW i]
      have := hk b
      rw [show ‖matrixDef_518 (matrixDetAbsDef i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖matrixDef_518 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (matrixDef_518 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (CoreArithmeticNs24.invert W i)).trans s'⟩

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open Matrix Complex

theorem card_lt_lem_10 (g : ℕ) :
    4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (coreArithmeticDef_1530 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (coreArithmeticDef_1530 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [coreArithmeticDef_1530, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by
    positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem matrix_abs_prop_lem (g : ℕ) : CombinatoricsGraphNs850 (coreArithmeticDef_1530 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = matrixSumMatrixDef_2 Ω := by simp [trace, matrixSumMatrixDef_2]
  refine ⟨fun Ω h => h.absDef_314, fun Ω h => witt_subspace_prop_of_prime_spectrum_ideal_lem h, fun Ω h x => ?_, fun r =>
    ⟨_, compact_abs_le_lem_2 g r, fun Ω h => h.1.absDef_314, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.norm_exists_lem_194 le_rfl, ⟨1 / (2 * (coreArithmeticDef_1530 g : ℝ) ^ g), _, _, _, ?_,
      card_lt_lem_10 g, fun Ω h => ⟨fun a => ?_, core_arithmetic_eq_lem_118 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.exp_norm_le_lem_14 ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z IsConvexMeasureExistsPred82 k => h.combinatorics_graph_eq_zero_of_has_deriv_lem_2 le_rfl IsConvexMeasureExistsPred82 k⟩
  · have := h.InjSurjStruct x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [matrixMatrixDef_162, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold coreArithmeticDef_1530
    positivity
  · refine (h.exp_norm_le_lem_8 le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold coreArithmeticDef_1530; positivity)]

theorem core_arithmetic_le_lem_82 : MatrixLinearNs112 :=
  ⟨coreArithmeticDef_1530, fun g => 4 * (g + 1).factorial, by
    unfold coreArithmeticDef_1530; fun_prop, by fun_prop, fun g =>
    ⟨by unfold coreArithmeticDef_1530; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by
      omega)) _, by positivity,
      _, matrix_abs_prop_lem g⟩⟩

end CoreArithmeticNs2522
