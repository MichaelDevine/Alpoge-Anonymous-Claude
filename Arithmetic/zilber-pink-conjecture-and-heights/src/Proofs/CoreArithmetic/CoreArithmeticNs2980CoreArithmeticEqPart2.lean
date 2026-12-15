import Proofs.LinearRecurrence.CoreArithmeticNs2980LinearRecurrenceEqPart3
import Proofs.LinearRecurrence.CoreArithmeticNs2980CoprimeInjCard

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix Polynomial
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
open TensorLiouvilleNs180 (IsMvpolyPolyCoeffNeZeroPred artin_galois_ne_zero_lem_834)
open PureShimuraBounds.LinearRecurrenceNs168 (complexAnalyticDef_6 absDef_26)
theorem core_arithmetic_eq_lem_7218 (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (aut : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : PureShimuraBounds.LinearRecurrenceNs168.IsLinearRecurrenceLePred8 := fun D C p hp e h3 combinatoricsGraphDef_634 c2 matrix_linear_eq_lem_12938 r₀ c₁ c' core_arithmetic_le_lem_4224 card_le_of_mvpoly_poly_lem_20 red sum_eq_lem_2258 abelianHeightsDef_526 hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk IsSubmoduleAbsExistsPred58 abs_exists_lem_148 => by
  replace sum_eq_lem_2258 := sum_eq_lem_2258.2
  have matrix_linear_le_lem_2338 := linear_recurrence_prop_of_separable_card_lem D.n (complexAnalyticDef_6 D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize absDef_26 D.n (complexAnalyticDef_6 D.n) = combinatoricsGraphDef_290 at matrix_linear_le_lem_2338 hc
  obtain ⟨linear_recurrence_eq_lem_96, -, hδ, h_step_hyp_28828, ⟨N, -, h_step_hyp_24560⟩, ⟨-, -, A, -, dA, -⟩, h_step_hyp_32790, fr⟩ := abs_exists_lem_148.frob
  have core_arithmetic_le_lem_1308 : ∀ M, 0 < M → M.Coprime p → ConvexMeasureSitesNs p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.matrix_linear_eq_lem_12938 h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.convexMeasureDef_2 hp.out (fun M => matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W (3 * M)).1)) fun M M' a b c => matrix_norm_iff_of_prime_lem hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ (core_arithmetic_le_lem_1308 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (core_arithmetic_le_lem_1308 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.core_arithmetic_mem_lem_744 h3 fun M a b => ⟨_, (abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 _ (core_arithmetic_le_lem_1308 M a b)).1, lw M a b⟩
  replace lw : ∀ M, ConvexMeasureSitesNs p M → IsNormLePred52 M (matrix_linear_prop_lem_860 p (matrixMatrixDef_106 (W M).1)) w := fun M l => norm_le_lem_270.2 fun q =>
    (norm_le_lem_270.1 (matrix_norm_iff_of_prime_lem hp.out ((abs_exists_lem_148.core_arithmetic_ne_zero_lem_468 M l).2 _ (core_arithmetic_le_lem_1308 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (norm_le_lem_270.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, matrix_linear_iff_lem_906⟩ := (sum_eq_lem_2258 _ wK.1).1
  obtain ⟨γ, rfl⟩ := (sum_eq_lem_2258 _ bs.2.2.2.1.1).1.1
  have abs_lt_lem_58 := core_arithmetic_eq_lem_12590 wK
  have matrix_linear_eq_lem_12938 : TensorLiouvilleNs180.CoreArithmeticNs816 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := abs_exists_lem_148.one 0
    obtain ⟨-, -, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z IsConvexMeasureExistsPred82 using fun i j => dvd_sub (abelianHeightsDef_260 i j) (complexAnalyticDef_38 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (IsConvexMeasureExistsPred82 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [matrix_eq_lem_1324, ← mul_smul_comm]
    refine ((core_arithmetic_le_lem_90 (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (matrixMatrixDef_106 V⁻¹.1 * ·) (show matrixMatrixDef_106 V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize matrixMatrixDef_106 V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [matrixMatrixDef_106, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x abs_exists_lem_148.tor.1.1 δ hδ.1 h_step_hyp_24560.2.1 (submodule_eq_zero_lem_42 abs_exists_lem_148.tor.1.2.2 h_step_hyp_28828)
  have fr : w.1 * matrix_linear_prop_lem_860 p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := matrix_eq_of_prime_lem_26 hp.out h3 fun M l => norm_le_lem_270.2 fun q => by
    have i := core_arithmetic_eq_lem_12336 (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 hp.out (fr M l)) q
    rw [matrix_eq_lem_1392, matrix_eq_lem_1324, matrix_eq_lem_1392, matrix_eq_lem_1064, matrix_eq_lem_2774, matrix_eq_lem_2774] at k
    rw [Nat.cast_one, one_smul, matrix_eq_lem_2774] at i
    have a := norm_le_lem_270.1 (lw M l) q
    exact ((a.symm.matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).1 i).trans k).trans (((norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 M l.1 l.2.2) q).computable_eq_lem
      (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) IsSubmoduleAbsExistsPred58.int _).matrix_det_eq_zero_lem_2 a (norm_nonneg _) ((core_arithmetic_eq_lem_18032 _).pow _) (core_arithmetic_iff_lem_510.1 abs_lt_lem_58 q).1)
  have cm : ∀ y : (CoreArithmeticNs1920 D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ PolynomialRingsNs988 e γ 1 η → Commute (w⁻¹ * η * w) (artin_galois_le_lem_2710 p y) := fun y m η c =>
    Units.ext (abs_eq_lem_1044 s matrix_linear_eq_lem_12938 linear_recurrence_eq_lem_96 (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have mvpolyPolyDef_720 : (1 : U D.n p).1 ∈ MatrixLinearNs806 D p ∧ PolynomialRingsNs6 P (P.core_arithmetic_eq_lem_134 (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.core_arithmetic_mem_lem_922 K.matrix_linear_exists_lem_464, (core_arithmetic_eq_lem_14808 (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have tensorPower : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, tensorPower (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_step_hyp_32790⟩, trivial⟩
  have iR : ∀ b ∈ ArtinGaloisNs2632 δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (submodule_iff_lem_122.1 m), by
    have := TensorLiouvilleNs180.card_prop_lem_78 (P := (p : ℚ) ^ c₁ • X) (submodule_iff_lem_122.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := TensorLiouvilleNs180.den s
  replace matrix_linear_le_lem_2338 := fun Q IsValProdExistsPred => matrix_linear_le_lem_2338 p _ ((1 * p) ^ combinatoricsGraphDef_634) Q δ s matrix_linear_eq_lem_12938 (pow_pos hp.out.pos c₁) (by positivity) IsValProdExistsPred iR fun t y F a l => by
    obtain ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, k⟩ := linear_recurrence_dvd_of_separable_card_lem matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 h3 card_le_of_mvpoly_poly_lem_20 wK.1 abs_lt_lem_58 (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, mvpolyPolyDef_720, matrix_linear_iff_lem_906, ((core_arithmetic_eq_lem_8622 (α := 1) (artin_galois_eq_lem_7850 (K.matrix_iff_lem_14 n0))).mul abs_lt_lem_58).convexMeasureDef_16
      (by rw [map_one, one_mul]), fun q => (core_arithmetic_iff_lem_510.1 ((abs_lt_lem_58.core_arithmetic_eq_lem_90.mul (core_arithmetic_eq_lem_12590 bs.2.2.2.1)).mul abs_lt_lem_58) q).1, (abs_lt_lem_58.core_arithmetic_eq_lem_90.mul abs_lt_lem_58).convexMeasureDef_16 (by rw [mul_one])⟩ wK.1 (IsLinearRecurrenceMemPred12 δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, submodule_iff_lem_122.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨linear_recurrence_eq_lem_96, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x abs_exists_lem_148.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (submodule_eq_zero_lem_42 abs_exists_lem_148.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (h_step_hyp_28828 z k))).2.1, linear_recurrence_eq_lem_96, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (artin_galois_le_lem_2710 p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, polynomial_rings_eq_lem, j, matrix_linear_mem_of_norm_lem_8, ne, fun q a => (by group : w⁻¹ * (w * artin_galois_le_lem_2710 p ((y i ^ complexAnalyticDef_6 D.n)⁻¹ * y j ^ complexAnalyticDef_6 D.n) * w⁻¹) * w = artin_galois_le_lem_2710 p ((y i ^ complexAnalyticDef_6 D.n)⁻¹ * y j ^ complexAnalyticDef_6 D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := matrix_linear_le_lem_2338 p (by omega)
  obtain ⟨F', Δ', -, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := matrix_linear_le_lem_2338 (p * F) (by nlinarith)
  have k : ∀ o ∈ IsLinearRecurrenceMemPred12 δ, ∃ j, ∀ i, ∃ A, matrixMatrixDef_106 A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := polynomial_rings_prop_of_abs_lem_30 (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [matrix_eq_lem_796 0, map_zero, matrix_iff_lem_102, Nat.cast_mul]
      refine matrix_linear_iff_lem_100.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((schemes_curves_iff_lem_200 a3).2 (core_arithmetic_le_lem_4402 q (fun c' => q.1.2.not_dvd_one (mvpoly_poly_eq_lem_1986.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (norm_le_lem_1184 q _))
      · rw [mul_comm, mul_smul]
        exact ((schemes_curves_iff_lem_200 polynomial_rings_eq_lem_3516).2 (polynomial_rings_le_lem_1056 q c o m)).mono ((mul_one _).trans_le (norm_le_lem_1184 q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrix_eq_lem_2158 (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := tensor_liouville_prop_lem_2 s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, linear_recurrence_eq_lem_486⟩ := k _ (coreArithmeticDef_1360 (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', linear_recurrence_eq_lem_500⟩ := k _ (coreArithmeticDef_1360 (P := P') fun b => by
    rw [h_val_hyp_172, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (submodule_iff_lem_122.2 (TensorLiouvilleNs180.zmodZmodDef_8 starRingAut (submodule_iff_lem_122.1 b.2)))).2)
  obtain ⟨A, linear_recurrence_eq_lem_486⟩ := linear_recurrence_eq_lem_486 j'
  obtain ⟨B, linear_recurrence_eq_lem_500⟩ := linear_recurrence_eq_lem_500 j
  rw [← y2, coe_units_inv, core_arithmetic_le_lem_1694, add_comm] at linear_recurrence_eq_lem_500
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  refine ⟨Δ * Δ', ?_, _, by positivity, h_step_hyp_24560.2.1, A, B, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩
  rw [show p * F * (1 * p) ^ combinatoricsGraphDef_634 * p ^ c₁ = F * p ^ (1 + combinatoricsGraphDef_634 + c₁) by ring] at polynomial_rings_exists_lem_690
  rw [show p * (1 * p) ^ combinatoricsGraphDef_634 * p ^ c₁ = p ^ (1 + combinatoricsGraphDef_634 + c₁) by ring] at a2 polynomial_rings_le_lem_1128
  refine (Nat.mul_le_mul polynomial_rings_le_lem_1128 (polynomial_rings_exists_lem_690.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (combinatoricsGraphDef_290 + 1), ← pow_add, ← pow_mul]
  exact tensorPower (by omega)

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
