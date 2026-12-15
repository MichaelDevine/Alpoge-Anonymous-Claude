module
public import Proofs.ArtinGalois.CurveReductionProdEqSum
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLe

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

def ArtinGaloisNs502.core_arithmetic_prop_of_card_lem_40 (s : ArtinGaloisNs502) (Q : ℝ) : ℝ :=
  Q * (((s.σ.coreArithmeticDef_362 * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.coreArithmeticDef_362 * s.β.d) *
    ((((s.σ.coreArithmeticDef_362 * s.β.d : ℕ) : ℝ) * ((4 * s.wittSubspaceDef_754 : ℕ) : ℝ) + 1) *
      (2 * ((coreArithmeticDef_1262 s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.coreArithmeticDef_362 * s.β.d - 1)))

theorem ArtinGaloisNs502.exp_le_lem_88 (s : ArtinGaloisNs502) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.core_arithmetic_prop_of_card_lem_40 Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.coreArithmeticDef_362 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.wittSubspaceDef_754 : ℕ) : ℝ) + 1) *
      (2 * ((coreArithmeticDef_1262 s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.core_arithmetic_prop_of_card_lem_40 Q = K * Q ^ (n - 1 + 1) := by
    rw [ArtinGaloisNs502.core_arithmetic_prop_of_card_lem_40, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace ArtinGaloisNs1470

variable {s : ArtinGaloisNs502} {d : ℕ} {la : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d} {X : SchemesCurvesNs262 s.σ.g d}
  {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (C : ArtinGaloisNs1470 la X e) {f : CoreArithmeticStruct508 s.σ.g → X.K}

theorem artin_galois_prop_of_inf_place_lem_14 (hT : CoreArithmeticStruct80) {Q : ℝ} {lam : CoreArithmeticStruct508 s.σ.g → ℝ}
    (hf : ∀ k : CoreArithmeticNs88 s.σ.g, ArtinGaloisNs2306 (X.SchemesCurvesStruct118 k.1) ((C.mvpolyPolyDef_368 hT).submodule_eq_lem_8 (X.SchemesCurvesStruct118 k.1) k.1)
      ((C.mvpolyPolyDef_368 hT).norm s.logSumDef_4 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : CoreArithmeticStruct508 s.σ.g → X.F} (matrix_linear_exists_lem_1318 : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {abs_eq_lem_636 : X.F} (hq : ∀ i, v (abs_eq_lem_636 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (coreArithmeticDef_1262 s.σ.g 4)} (hpos : 0 < lam ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.core_arithmetic_prop_of_card_lem_40 Q ≤ B * lam ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : ArtinGaloisNs1850 s, C.InfPlaceStruct f T (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636) z pivot v B := by
  classical
  have h_mem_hyp_3670 : ∀ i, f i ∈ X.SchemesCurvesStruct118 i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := MatrixLinearNs2866.matrix_sum_exists_lem_8 (C.witt_subspace_prop_lem_730 hT 4)
    (hf (CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)
    (fun a => matrix_linear_exists_lem_1318 _) (fun a => ht' _)
  obtain ⟨T, hTi, h_step_hyp_8726, h_mem_hyp_3310, h_mem_hyp_1064, h_step_hyp_26824, h_step_hyp_45116⟩ := ArtinGaloisNs1850.prod_eq_of_sum_lem_20 (s := s) true false
    (L := primeSpectrumAbsDef (C.cardInfPlaceDef v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.artin_galois_le_lem_612.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [h_mem_hyp_3310] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have mvpoly_poly_supp_mem_lem_114 : v (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 (.inl j)) * lam j ≤ 1 := by
        simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (matrix_linear_exists_lem_1318 j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.matrixDef_10 η).matrixMatrixDef_2 v s.logSumDef_4 (C.artin_galois_prop_lem_426 f η (.inl j)) ≤ lam j :=
        ((C.mvpolyPolyDef_368 hT).artin_galois_le_lem_498 (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.norm_eq_lem_98]
      calc _ ≤ v (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := mvpoly_poly_supp_mem_lem_114
        _ ≤ _ := hr
    cases b
    · have h0 : T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 (.inr false) = 0 := by simp [ArtinGaloisNs1850.tensorLiouvilleDef_6, h_step_hyp_8726]
      rw [h0, Frame.norm_eq_lem_98, map_zero, zero_mul]
      positivity
    · simp only [ArtinGaloisNs1850.tensorLiouvilleDef_6, one_smul]
      exact C.witt_subspace_le_of_inf_place_lem_34 hη _
  · have mvpoly_poly_supp_mem_lem_114 : ∀ a, T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 (s.coreArithmeticDef_560 a) =
        (t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [ArtinGaloisNs1850.tensorLiouvilleDef_6, hTi, CoreArithmeticNs88.card_prod_ne_zero_lem]
    have h_eq_hyp_8270 : (Matrix.of fun l a => ((C.matrixDef_10 (T.line l)).artinGaloisDef_116
        ((C.matrixDef_10 (T.line l)).triv 4 (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 c' • C.artin_galois_prop_lem_426 f (T.line l) c') ^ (T.polynomialRingsDef_1234 l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.matrixDef_10 (c l)).primeSpectrumSubmoduleCoeffDef 4
          (fun a => (t ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [h_step_hyp_45116 X.K (fun c' => T.tensorLiouvilleDef_6 A (fun i => (t i)⁻¹) abs_eq_lem_636 c' • C.artin_galois_prop_lem_426 f (T.line l) c') l, h_step_hyp_26824 l, h_mem_hyp_1064]
      simp only [mvpoly_poly_supp_mem_lem_114, Frame.primeSpectrumSubmoduleCoeffDef, ArtinGaloisNs1470.artin_galois_prop_lem_426, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.artin_galois_exists_of_matrix_coeff_lem h_mem_hyp_3670 T
      (fun a => by rw [mvpoly_poly_supp_mem_lem_114]; exact inv_ne_zero (matrix_linear_exists_lem_1318 _)) (h_eq_hyp_8270 ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩ ≤ s.core_arithmetic_prop_of_card_lem_40 Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨CoreArithmeticNs88.card_prod_ne_zero_lem s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.core_arithmetic_prop_of_card_lem_40 Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end ArtinGaloisNs1470

end Arithmetic2.CurveReduction
