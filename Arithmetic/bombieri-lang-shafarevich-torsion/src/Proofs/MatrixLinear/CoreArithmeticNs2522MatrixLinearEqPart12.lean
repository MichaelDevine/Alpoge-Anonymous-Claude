import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522MatrixMatrix70
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CardNormSum

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : CoreArithmeticNs194 ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem matrix_linear_eq_lem_12612 (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) * (ex (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * term Ω c l) := by
  have e₁ : IsIdealCardAbsExistsPred (a + c) l = artinGaloisDef_132 a.1 + IsIdealCardAbsExistsPred c l := funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • IsIdealCardAbsExistsPred b l - artinGaloisDef_132 b.1 := fun b =>
    funext fun i => by simp [IsIdealCardAbsExistsPred, artinGaloisDef_132]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← matrix_linear_eq_lem_4958, sym, convex_measure_exists_lem_240, ofReal_sub, ← matrix_linear_eq_lem_3812, Prod.fst_add, Prod.snd_add, matrix_linear_eq_lem_7634, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, matrix_linear_eq_lem_12170 h (artinGaloisDef_132 a.1) (IsIdealCardAbsExistsPred c l),
    dotProduct_comm (artinGaloisDef_132 c.2)]
  congr 1
  ring

theorem has_deriv_sum_eq_lem_6 (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z))) * (IsIdealCardAbsExistsPred c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ z) * (IsIdealCardAbsExistsPred c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := exp_norm_le_of_matrix_lem_8 h c (Real.pi * (2 * ‖z‖) + 1)
  refine has_deriv_sum_eq_of_norm_lem one_pos ((exp_abs_sum_eq_lem_2.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖IsIdealCardAbsExistsPred c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖IsIdealCardAbsExistsPred c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, diff_exp_norm_eq_lem_2, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem has_deriv_sum_eq_lem_10 (h : MatrixLinearNs1282 Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * mvpoly_poly_ideal_eq_zero_lem_10 Ω (t • a + c) (some j))
      (a.1 j * CoreArithmeticNs1748 Ω c + Real.pi * I * ∑' l, 2 * (IsIdealCardAbsExistsPred c l ⬝ᵥ convex_measure_exists_lem_240 Ω a) * (IsIdealCardAbsExistsPred c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (has_deriv_eq_lem_104 h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (has_deriv_sum_eq_lem_6 h.2 c (convex_measure_exists_lem_240 Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((norm_eq_lem_54 h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((norm_eq_lem_54 h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← exp_norm_sum_eq_lem, ← exp_norm_sum_eq_lem, matrix_linear_eq_lem_10374 h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, mvpoly_poly_eq_lem_4, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := matrix_linear_eq_lem_12612 h.1 c (t • a) l
    simp only [matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, IsIdealCardAbsExistsPred, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, mvpoly_poly_eq_lem_4, sym]

theorem CoreArithmeticNs194.MatrixLinearNs1850.sum_eq_lem_1662 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W)
    (hA : ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) (c : V ν) (j : ν) : mvpoly_poly_ideal_eq_zero_lem_10 Ω c (some j) =
      κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) * ∑ i, mvpoly_poly_ideal_eq_zero_lem_10 W (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (some i) * A i j := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := has_deriv_eq_lem_104 h_step_hyp_61992 c a
  simp only [h.card_exists_lem_116 c, map_smul] at h1
  have h2 := h1.unique ((has_deriv_eq_lem_104 hW (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem CoreArithmeticNs194.MatrixLinearNs1850.sum_exists_lem_174 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W)
    (hA : ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278 →
      ∑' l, IsIdealCardAbsExistsPred c l j * IsIdealCardAbsExistsPred c l k * term Ω c l = κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) *
        (CoreArithmeticNs1748 W d * δ + ∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) j * (IsIdealCardAbsExistsPred d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (has_deriv_sum_eq_lem_10 hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)))
  have h2 := (has_deriv_sum_eq_lem_10 h_step_hyp_61992 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.sum_eq_lem_1662 h_step_hyp_61992 hW hA, hd, map_add, map_smul, ← T.sym_map c, PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.matrix_linear_eq_lem_9632,
      ofReal_add, PolynomialRingsNs1402.artin_galois_eq_lem_10166, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (IsIdealCardAbsExistsPred d l ᵥ* A) k * (IsIdealCardAbsExistsPred d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((norm_eq_lem_406 hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) j * (IsIdealCardAbsExistsPred d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (IsIdealCardAbsExistsPred d l ᵥ* A) k * (IsIdealCardAbsExistsPred d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, IsIdealCardAbsExistsPred c l j * IsIdealCardAbsExistsPred c l k * term Ω c l = ∑' l, IsIdealCardAbsExistsPred c l k * (IsIdealCardAbsExistsPred c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have core_arithmetic_eq_lem_23628 : ∑ i, (T.map a).1 i * (CoreArithmeticNs1748 W d * A i j) = CoreArithmeticNs1748 W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, mvpoly_poly_eq_lem_4, ofReal_one, one_mul, ← hd, core_arithmetic_eq_lem_23628] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}

theorem CoreArithmeticNs194.MatrixLinearNs1850.matrix_det_eq_lem_260 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) :
    ∃ B : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      matrixMatrixDef_232 Ω c = (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • matrixMatrixDef_232 W (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := combinatorics_graph_prop_of_matrix_det_lem_4 A
  choose δ hδ using h.sum_exists_lem_174 h_step_hyp_61992 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none => simp [vecMul, dotProduct, Fintype.sum_option, core_arithmetic_eq_lem_7624 h_step_hyp_61992.1, core_arithmetic_eq_lem_7624 hW.1, h.2.2 c, mvpoly_poly_eq_lem_4, mul_assoc]
  | some p =>
    rw [sum_eq_lem_1056, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, core_arithmetic_eq_lem_7624 hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [sum_eq_lem_1056, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (norm_eq_lem_406 hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end CoreArithmeticNs2522
