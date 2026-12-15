import Proofs.MatrixLinear.CoreArithmeticNs170MatrixEq1448
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearNs180
import Proofs.MatrixLinear.CoreArithmeticNs170MatrixLinearExistsPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
open Matrix Finset NormedSpace Filter Topology
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 IsMatrixLinearExistsPred494)
open CoreArithmeticNs3740.A
variable {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A B : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {g h : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
open CoreArithmeticNs3740 (IsConvexMeasureExistsPred44 IsMatrixLinearExistsPred208 MatrixLinearNs1074 MatrixLinearNs1016)
open MatrixLinearNs1676.MatrixLinearNs2072
variable {X : ℕ} {q : ℚ}
theorem matrix_linear_exists_lem_1416 (matrix_sum_eq_zero_lem_18 : MatrixLinearNs1074) (core_arithmetic_eq_lem_10090 : MatrixLinearNs1016) (n m : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 m)) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 33) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) ρ ψ a z y t e X q, D.n ≤ n → CoreArithmeticNs3162 (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x = Pᵀ * P ∧ (∀ b ∈ CoreArithmeticNs3620 ρ a d, b ∈ matrixMatrixDef_34.range) ∧ ArtinGaloisJoinNs (N := N) {b | Commute b (artin_galois_iff_lem_86 a)}
      (Submodule.span ℤ (CoreArithmeticNs3620 ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, matrix_linear_eq_lem_12938, h3⟩ := And.intro (core_arithmetic_eq_lem_10090 n) (And.intro (matrix_sum_eq_zero_lem_18 n) (matrix_linear_exists_lem_526 m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * matrix_linear_eq_lem_12938, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, mvpolyPolyIdealDef_138⟩ := R.pair
  have o : D.MatrixLinearNs62 D 1 := (p.inv 0).2.1 ▸ det_eq_lem_328 (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, mvpolyPolyDef_720, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (matrix_eq_lem_1448.2 ⟨1, one_pos, le_rfl, 1, by simp [sum_eq_lem_954]⟩)
    ⟨R.cut.2.1, by simp [sum_eq_lem_954]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x mvpolyPolyDef_720
  obtain ⟨P, P', i, coreArithmeticDef_482⟩ := matrix_linear_eq_lem_7766 (show (artin_galois_iff_lem_86 ψ * wittSubspaceDef_1018 ρ z x).PosDef from matrix_linear_eq_lem_5316 p R.cut.2.1 mvpolyPolyIdealDef_138 hx)
  have i' := mul_eq_one_comm.1 i
  choose k linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun j => matrix_eq_lem_1448.1 (R.den.1 j)
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • artin_galois_iff_lem_86 (ρ j) ∈ matrixMatrixDef_34.range := ⟨∏ j, k j, prod_pos fun j _ => linear_recurrence_eq_lem_476 j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (linear_recurrence_eq_lem_486 j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (linear_recurrence_eq_lem_500 j) _⟩
  have int : ∀ b ∈ CoreArithmeticNs3620 ρ a d, b ∈ matrixMatrixDef_34.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := matrix_eq_lem_1448.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [combinatoricsGraphDef_26, smul_sum, smul_comm d, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, artin_galois_iff_lem_86 a} ∪ Set.range fun j => d • combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (U.1ᵀ j)))
  have s1 : s ⊆ CoreArithmeticNs3620 ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (artin_galois_iff_lem_86 a)ᵀ * (Pᵀ * P) = Pᵀ * P * -artin_galois_iff_lem_86 a := by
    rw [← coreArithmeticDef_482, ← mul_assoc, matrix_linear_eq_lem_2466 p, neg_mul, mul_neg, mul_assoc, mul_assoc, (matrix_linear_mem_lem_486 p (.refl _) (matrix_linear_eq_lem_3282 p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (CoreArithmeticNs1920 m ℝ)) = {b | Commute b (artin_galois_iff_lem_86 a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (matrix_linear_eq_lem_3282 p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← sum_eq_lem_954, ← submodule_mem_lem_64, ← one_mulVec (Pi.single j 1), ← map_one matrixMatrixDef_34, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, complex_analytic_eq_lem_734, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (contDef_18 ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • combinatoricsGraphDef_26 ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (matrix_linear_mem_lem_388 p mvpolyPolyIdealDef_138 R.convex_measure_eq_lem_564 u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (val_lt_lem_128 i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (PolynomialRingsNs1210.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine matrix_linear_prop_lem_2090 i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [artin_galois_iff_lem_86, trace, mul_apply] using this) two_pos.le
      refine matrix_linear_prop_lem_2090 (y := -(d • combinatoricsGraphDef_26 ρ (L.matrixDef_210 D.L x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (U.1ᵀ j))))) i (by
        simp only [← coreArithmeticDef_482, transpose_smul, smul_mul_assoc, ← mul_assoc, artin_galois_eq_zero_lem_764 p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, matrix_linear_eq_lem_4548 p hx, mul_assoc]) (by positivity) ?_
      have mvpoly_poly_eq_lem_1986 := (matrix_sum_eq_zero_lem R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (matrix_linear_le_lem_2120 hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact computable_le_lem_16 PolynomialRingsNs1210 (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans PolynomialRingsNs1210)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans PolynomialRingsNs1210)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (artin_galois_iff_lem_86 a)ᵀ * bᵀ = bᵀ * (artin_galois_iff_lem_86 a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have h_le_hyp_10246 : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (core_arithmetic_eq_lem_482 i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * y from h_le_hyp_10246.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * artin_galois_iff_lem_86 a - aQ * y - (artin_galois_iff_lem_86 a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, coreArithmeticDef_482, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
