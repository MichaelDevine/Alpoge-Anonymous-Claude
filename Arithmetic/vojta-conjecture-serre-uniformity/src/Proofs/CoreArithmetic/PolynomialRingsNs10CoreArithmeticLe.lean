module

public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section

namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10

variable {G H K : ℕ → ℕ}

private lemma core_arithmetic_le_lem_3590 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := core_arithmetic_le_lem_3590 hG x; simp only [id]; omega) h b

private lemma core_arithmetic_le_lem_262 (hG : CoreArithmeticNs3170 G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using combinatorics_graph_le_lem_1586 hG hn b

private lemma abs_le_lem_634 (hG : CoreArithmeticNs3170 G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := core_arithmetic_le_lem_3590 hG (G^[k] b)
    omega

private lemma matrix_linear_le_lem_1186 (hG : CoreArithmeticNs3170 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (abs_le_lem_634 hG 99 b))

private lemma core_arithmetic_le_lem_2766 (hG : CoreArithmeticNs3170 G) {n : ℕ} (hn : 1 ≤ n) : CoreArithmeticNs3170 G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (core_arithmetic_le_lem_262 hG hn b)⟩

private lemma core_arithmetic_le_lem_188 (hG : CoreArithmeticNs3170 G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ jump G b :=
  combinatorics_graph_le_lem_1586 hG (matrix_linear_le_lem_1186 hG hi b) b

private lemma core_arithmetic_le_lem_3312 (hG : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ jump G b := by
  simpa using core_arithmetic_le_lem_188 hG (i := 0) (Nat.zero_le 9) b

private lemma mono_le_lem_112 (hG : CoreArithmeticNs3170 G) : CoreArithmeticNs3170 (jump G) :=
  ⟨fun a _ hab => (combinatorics_graph_le_lem_1586 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (core_arithmetic_le_lem_3312 hG b)⟩

private lemma abs_le_of_mono_lem (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma core_arithmetic_le_lem_4904 (hK : CoreArithmeticNs3170 K) (h : ∀ b, H b ≤ K b) (b : ℕ) : jump H b ≤ jump K b :=
  (abs_le_of_mono_lem hK.1 h _ b).trans (combinatorics_graph_le_lem_1586 hK (abs_le_of_mono_lem hK.1 h 99 b) b)

private lemma core_arithmetic_le_lem_572 (hG : CoreArithmeticNs3170 G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨core_arithmetic_le_lem_2766 hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem deriv_eq_lem_370 : IsArtinGaloisEqPred2006 := by
  intro core_arithmetic_eq_lem_13166 nat_deg_ne_zero_of_coeff_lem count dependent h_step_hyp_59276 core_arithmetic_eq_zero_lem_540 h_step_hyp_1492 cramer h_step_hyp_63236 quot span simple deriv norm
    h_step_hyp_14754 matrix_linear_eq_lem_7442 etale matrix_linear_eq_lem_6808 mvpoly_poly_eq_lem_2412 integral contDef_14 G G' matrix_eq_zero_lem_168
  obtain ⟨hG, hTop⟩ := matrix_eq_zero_lem_168
  have hJ1 := mono_le_lem_112 hG
  have hJ2 := mono_le_lem_112 hJ1
  have h_eq_hyp_3854 := core_arithmetic_le_lem_572 hG
  have h_eq_hyp_9610 := core_arithmetic_le_lem_572 hJ2
  have h_le_hyp_10146 : ∀ j ≤ 9, ∀ i, CoreArithmeticNs78 1 G^[99 ^ j] (jump (jump G))^[99 ^ i] := fun j hj i =>
    ⟨core_arithmetic_le_lem_2766 hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (core_arithmetic_le_lem_4904 hJ1 (core_arithmetic_le_lem_188 hG hj) b).trans
        (core_arithmetic_le_lem_262 hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have IsZmodZmodLtPred : ∀ i ≤ 8, Lift (jump (jump G))^[99 ^ i] G' := fun i hi =>
    ⟨(h_eq_hyp_9610 i).1, fun b => ((h_eq_hyp_9610 i).2 b).trans
      ((core_arithmetic_le_lem_188 hJ2 (by omega) b).trans (hTop b))⟩
  have h_step_hyp_58754 : CoreArithmeticNs78 1 G^[99 ^ 1] G' :=
    ⟨core_arithmetic_le_lem_2766 hG (by norm_num), fun b => (core_arithmetic_le_lem_4904 hJ1 (core_arithmetic_le_lem_188 hG (by norm_num)) b).trans
      ((core_arithmetic_le_lem_3312 hJ2 b).trans (hTop b))⟩
  have h_eq_hyp_7136 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_3854 0)
  have h_eq_hyp_772 := count _ _ (h_eq_hyp_3854 0)
  have h_eq_hyp_5296 := dependent _ _ (h_eq_hyp_3854 1) h_eq_hyp_7136 h_eq_hyp_772
  have h_eq_hyp_8366 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_3854 2)
  have h_eq_hyp_2186 := h_step_hyp_59276 _ _ (h_eq_hyp_3854 2) h_eq_hyp_5296
  have h_step_hyp_41968 : ∀ i, WittSubspaceNs60 (jump (jump G))^[99 ^ i] := fun i =>
    nat_deg_ne_zero_of_coeff_lem _ _ (h_le_hyp_10146 1 (by norm_num) i) h_eq_hyp_7136
  have h_eq_hyp_7564 := matrix_linear_eq_lem_6808 _ _ (h_le_hyp_10146 3 (by norm_num) 5) h_eq_hyp_8366 h_eq_hyp_2186
  have h_eq_hyp_2762 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_9610 0)
  have h_eq_hyp_6660 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_9610 1)
  have h_eq_hyp_2394 := count _ _ (h_eq_hyp_9610 1)
  have h_eq_hyp_7110 := core_arithmetic_eq_zero_lem_540 _ _ (h_eq_hyp_9610 1)
  have h_eq_hyp_8784 := cramer _ _ (h_eq_hyp_9610 1) h_eq_hyp_2762 (h_step_hyp_41968 1)
  have h_eq_hyp_2730 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_9610 2)
  have h_eq_hyp_3074 := count _ _ (h_eq_hyp_9610 2)
  have h_eq_hyp_4396 := core_arithmetic_eq_zero_lem_540 _ _ (h_eq_hyp_9610 2)
  have h_eq_hyp_80 := dependent _ _ (h_eq_hyp_9610 2) h_eq_hyp_6660 h_eq_hyp_2394
  have h_eq_hyp_4522 := h_step_hyp_1492 _ _ (h_eq_hyp_9610 2) h_eq_hyp_7110
  have h_eq_hyp_6598 := cramer _ _ (h_eq_hyp_9610 2) h_eq_hyp_6660 (h_step_hyp_41968 2)
  have h_eq_hyp_2856 := h_step_hyp_63236 _ _ (h_eq_hyp_9610 2) h_eq_hyp_6660 h_eq_hyp_8784
  have h_eq_hyp_3050 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_9610 3)
  have h_eq_hyp_3010 := count _ _ (h_eq_hyp_9610 3)
  have h_eq_hyp_6014 := dependent _ _ (h_eq_hyp_9610 3) h_eq_hyp_2730 h_eq_hyp_3074
  have h_eq_hyp_6738 := h_step_hyp_1492 _ _ (h_eq_hyp_9610 3) h_eq_hyp_4396
  have h_eq_hyp_3466 := cramer _ _ (h_eq_hyp_9610 3) h_eq_hyp_2730 (h_step_hyp_41968 3)
  have h_eq_hyp_2316 := h_step_hyp_63236 _ _ (h_eq_hyp_9610 3) h_eq_hyp_2730 h_eq_hyp_6598
  have h_eq_hyp_4170 := quot _ _ (h_eq_hyp_9610 3) (h_step_hyp_41968 3) h_eq_hyp_80 h_eq_hyp_4522 h_eq_hyp_2856
  have h_eq_hyp_5788 := core_arithmetic_eq_lem_13166 _ _ (h_eq_hyp_9610 4)
  have h_eq_hyp_9300 := count _ _ (h_eq_hyp_9610 4)
  have h_eq_hyp_3896 := simple _ _ (h_eq_hyp_9610 4)
  have h_eq_hyp_6038 := dependent _ _ (h_eq_hyp_9610 4) h_eq_hyp_3050 h_eq_hyp_3010
  have h_eq_hyp_2244 := h_step_hyp_59276 _ _ (h_eq_hyp_9610 4) h_eq_hyp_6014
  have h_eq_hyp_760 := h_step_hyp_1492 _ _ (h_eq_hyp_9610 4) (core_arithmetic_eq_zero_lem_540 _ _ (h_eq_hyp_9610 3))
  have h_eq_hyp_578 := cramer _ _ (h_eq_hyp_9610 4) h_eq_hyp_3050 (h_step_hyp_41968 4)
  have h_eq_hyp_8568 := h_step_hyp_63236 _ _ (h_eq_hyp_9610 4) h_eq_hyp_3050 h_eq_hyp_3466
  have h_eq_hyp_1578 := quot _ _ (h_eq_hyp_9610 4) (h_step_hyp_41968 4) h_eq_hyp_6014 h_eq_hyp_6738 h_eq_hyp_2316
  have h_eq_hyp_1078 := h_step_hyp_14754 _ _ (h_eq_hyp_9610 4) h_eq_hyp_3010
  have h_eq_hyp_7038 := span _ _ (h_eq_hyp_9610 4) h_eq_hyp_3050 (h_step_hyp_41968 4) h_eq_hyp_6014 h_eq_hyp_3466 h_eq_hyp_2316 h_eq_hyp_4170
  have top := IsZmodZmodLtPred 5 (by norm_num)
  exact ⟨core_arithmetic_eq_lem_13166 _ _ top, nat_deg_ne_zero_of_coeff_lem _ _ h_step_hyp_58754 h_eq_hyp_7136, dependent _ _ top h_eq_hyp_5788 h_eq_hyp_9300,
    h_step_hyp_59276 _ _ top h_eq_hyp_6038, quot _ _ top (h_step_hyp_41968 5) h_eq_hyp_6038 h_eq_hyp_760 h_eq_hyp_8568,
    span _ _ top h_eq_hyp_5788 (h_step_hyp_41968 5) h_eq_hyp_6038 h_eq_hyp_578 h_eq_hyp_8568 h_eq_hyp_1578, simple _ _ top,
    deriv _ _ top h_eq_hyp_5788 (h_step_hyp_41968 5) h_eq_hyp_3896, norm _ _ top (h_step_hyp_41968 5),
    etale _ _ top matrix_linear_eq_lem_7442 h_eq_hyp_1078,
    integral _ _ top mvpoly_poly_eq_lem_2412 (h_step_hyp_41968 5) h_eq_hyp_2244 h_eq_hyp_7038 h_eq_hyp_7564,
    contDef_14 _ _ top (h_step_hyp_41968 5) h_eq_hyp_2244⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
