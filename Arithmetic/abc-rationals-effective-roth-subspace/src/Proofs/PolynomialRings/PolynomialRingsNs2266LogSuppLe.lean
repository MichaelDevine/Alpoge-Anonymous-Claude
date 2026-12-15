import Proofs.PolynomialRings.RothPolynomialRings994Part2
import Proofs.PolynomialRings.Arithmetic2PolynomialRings1122Part2
import Proofs.CoreArithmetic.CoreCardExistsPred32Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs2266
open Arithmetic2 Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem log_supp_le_of_mvpoly_poly_lem (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (PolynomialRingsNs2010 Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [PolynomialRingsNs2010, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold PolynomialRingsNs2010
    exact h1.trans
        (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem mvpoly_poly_le_lem_322 (a b : ℕ) (x y : ℤ) : 0 ≤ abelianHeightsDef_156 a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem core_arithmetic_le_lem_1612 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β)
    (val_fld_5594 : 1 ≤ C0)
    (val_fld_5610 : 0 ≤ C1) (h : ConvexMeasureNs48 a b δ β' C0 C1 Φ) : ConvexMeasureNs48 a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_supp_le_of_mvpoly_poly_lem Φ
  have diff_on_diff_exists_lem_8 : 1 ≤ Real.log (abelianHeightsDef_156 a b x y) := le_trans (by nlinarith [mul_nonneg val_fld_5610 hL]) hX
  have hpos : 0 < abelianHeightsDef_156 a b x y := by
    rcases (mvpoly_poly_le_lem_322 a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at diff_on_diff_exists_lem_8; linarith
  have hX1 : 1 ≤ abelianHeightsDef_156 a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem polynomial_rings_eq_lem_4764 (h : IsMvpolyPolyExistsPred10) : IsMvpolyPolyExistsPred164 := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (PolynomialRingsNs2010 Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem polynomial_rings_prop_lem_1758 (hC : WittSubspaceWeightNs10.Core.IsCardExistsPred32) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, PolynomialRingsNs32 (Fin 3) Unit Unit 2 1 k J₀ Q :=
  hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
    (by omega)

theorem polynomial_rings_prop_lem_1540 (hP : IsPolynomialRingsExistsPred276) (hL : IsMvpolyPolyLePred72)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, PolynomialRingsNs32 (Fin 3) Unit Unit 2 1 k J₀ Q) : IsMvpolyPolyExistsPred10 := by
  intro a b δ β hβ h_le_hyp_7222
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => core_arithmetic_le_lem_1612 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134⟩ hd⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_740 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsPolynomialRingsExistsPred276) (hL : IsMvpolyPolyLePred72)
    {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - mvpolyPolySqrtDef a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : Data2 a b δ Φ) :
    ConvexMeasureNs48 a b δ (1 / ((n : ℝ) + 1)) (polynomialRingsDef_144 B a b δ n) (polynomialRingsDef_852 B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134 hn
  have prop_fld_1940 : 3 ≤ polynomialRingsDef_496 δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (polynomialRingsDef_496 δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega)
        (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.matrix_linear_mem_of_mvpoly_poly_lem_134 hG hN hC Φ hΦ
  simpa [polynomialRingsDef_144, polynomialRingsDef_852] using this

theorem computable_eq_lem_1164 {B : ℕ → ℕ} (hB : IsCardLePred14 B) (hP : IsPolynomialRingsExistsPred276)
    (hL : IsMvpolyPolyLePred72) : IsMvpolyPolyLePred78 (polynomialRingsDef_144 B) (polynomialRingsDef_852 B) :=
  fun _ _ _ _ hn Φ hΦ => polynomial_rings_prop_of_mvpoly_poly_lem_740 hB hP hL hn Φ hΦ

theorem computable_eq_lem_1354 : Computable fun q : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_496 q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hδ (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 3) hδ) (computable_eq_lem_58 4)) (mvpoly_poly_deriv_exists_lem_52 hn (computable_eq_lem_58 1)))) (computable_eq_lem_58 2))
      (computable_eq_lem_58 8)

theorem computable_eq_lem_794 : Computable fun q : ℕ × ℕ => polynomialRingsDef_496 q.1 q.2 :=
  computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 Computable.fst (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 3) Computable.fst) (computable_eq_lem_58 4))
    (mvpoly_poly_deriv_exists_lem_52 Computable.snd (computable_eq_lem_58 1)))) (computable_eq_lem_58 2)) (computable_eq_lem_58 8)

theorem computable_eq_lem_948 {B : ℕ → ℕ} (artinGaloisDef_92 : Computable B) (h : IsMvpolyPolyLePred78 (polynomialRingsDef_144 B) (polynomialRingsDef_852 B)) : IsMvpolyPolyComputableExistsPred2 := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_144 B q.1 q.2.1 q.2.2.1 q.2.2.2 := mvpoly_poly_deriv_exists_lem_52
      (artinGaloisDef_92.comp computable_eq_lem_1354) (computable_eq_lem_58 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_852 B q.1 q.2.1 q.2.2.1 q.2.2.2 := mvpoly_poly_deriv_exists_lem_52
      (artinGaloisDef_92.comp computable_eq_lem_1354) (computable_eq_lem_58 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem computable_eq_lem_672 {B : ℕ → ℕ} (artinGaloisDef_92 : Computable B)
    (h : IsSqrtLePred10 (polynomialRingsDef_488 (polynomialRingsDef_144 B)) (polynomialRingsDef_332 (polynomialRingsDef_852 B))) : IsSqrtComputableExistsPred := by
  have c0 : Computable fun q : ℕ × ℕ => polynomialRingsDef_488 (polynomialRingsDef_144 B) q.1 q.2 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_92.comp computable_eq_lem_794) (computable_eq_lem_58 1)) (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) Computable.fst)
        (mvpoly_poly_deriv_exists_lem_52 Computable.snd (computable_eq_lem_58 1))))
      (computable_eq_lem_58 4)
  have c1 : Computable fun q : ℕ × ℕ => polynomialRingsDef_332 (polynomialRingsDef_852 B) q.1 q.2 :=
    mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (artinGaloisDef_92.comp computable_eq_lem_794) (computable_eq_lem_58 1))
        (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) (mvpoly_poly_deriv_exists_lem_52 Computable.fst (computable_eq_lem_58 1)))
      (mvpoly_poly_deriv_exists_lem_52 Computable.snd (computable_eq_lem_58 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem sqrt_eq_lem_14 (β : ℝ) : 6 - 2 * sqrtDef_4 β = 6 - Real.sqrt 30 - β := by
  unfold sqrtDef_4
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  linarith

theorem polynomial_rings_eq_lem_4132 {β MatrixLinearNs766 : ℝ} (hX : IsSqrtAbsNePred β MatrixLinearNs766) : IsAbsNeZeroPred78 β MatrixLinearNs766 := by
  intro c x y hD hF h_step_hyp_61424
  have hs := polynomial_rings_eq_lem_5790 c x y
  have coeff_ne_zero_of_val_lem : 4 * MatrixLinearNs1458 c x y ^ 3 ≠ ArtinGaloisNs2546 c x y ^ 2 := by
    intro he
    have h0 : 27 * polynomialRingsDef_570 c * PolynomialRingsNs2176 c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (MatrixLinearNs1458 c x y) (ArtinGaloisNs2546 c x y)).2 coeff_ne_zero_of_val_lem h_step_hyp_61424
  have e2 : ((4 * MatrixLinearNs1458 c x y ^ 3 - ArtinGaloisNs2546 c x y ^ 2 : ℤ) : ℝ) = 27 * (polynomialRingsDef_570 c : ℝ) *
      (PolynomialRingsNs2176 c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [sqrt_eq_lem_14]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (PolynomialRingsNs2176 c x y : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem polynomial_rings_eq_lem_2250 (h : IsSqrtExistsPred16) : IsSqrtExistsPred12 :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => polynomial_rings_eq_lem_4132 hX

theorem polynomial_rings_eq_lem_6754 {MatrixLinearNs766 : ℕ → ℕ} (hH : IsSqrtLePred2 MatrixLinearNs766)
    (zmodDef_324 : IsSqrtLePred8) : IsWittSubspaceLePred6 MatrixLinearNs766 ∧ IsSqrtLePred MatrixLinearNs766 := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := polynomial_rings_eq_lem_4132 (hH n hn)
    exact ⟨hf, (zmodDef_324 _ _ (by positivity) hn hf).1⟩
  · exact (zmodDef_324 _ _ (by positivity) hn (polynomial_rings_eq_lem_4132 (hH n hn))).2

theorem polynomial_rings_eq_lem_3564 (h : IsSqrtExistsPred12) (zmodDef_324 : IsSqrtLePred8) : IsSqrtExistsPred10 ∧ IsSqrtExistsPred4 :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun MatrixLinearNs766 hX => (zmodDef_324 β MatrixLinearNs766 hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun MatrixLinearNs766 hX => (zmodDef_324 β MatrixLinearNs766 hβ hβ' hX).2⟩

end ExplicitBounds.PolynomialRingsNs2266
