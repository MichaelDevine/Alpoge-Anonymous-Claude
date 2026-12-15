import Proofs.CoreArithmetic.CoreArithmeticNs1874CoreArithmeticMem
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2 IsLocalRing
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open CoreArithmeticNs1734 (WittSubspaceNs282)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {p ε : ℕ} {K F : Type} [Field K] [Field F] {ϱ h_step_hyp_29182 t : CoreArithmeticNs1920 n F}
variable (E : WittSubspaceNs282 p ε K F)
theorem artin_galois_eq_lem_738 : CoreArithmeticNs1734.IsCoreArithmeticEqPred284 := fun la ta n l H σ => by
  obtain ⟨c0, p0, h0⟩ := σ.core_arithmetic_le_lem_1712
  obtain ⟨c1, -, h1⟩ := la n l H σ
  obtain ⟨c2, -, h2⟩ := ta n l H σ
  refine ⟨c0 + c1 + c2, by omega, fun Λ p ε K F _ _ E μ b ϱ hp c hb bs h d a => ?_⟩
  have pr := E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1
  have u : ∀ c < p, IsUnit (c.factorial : E.W.toSubring) := fun c f => core_arithmetic_eq_of_prime_lem_4 E (pr.coprime_iff_not_dvd.2 fun z =>
    (pr.dvd_factorial.1 z).not_gt f).symm
  have γ : CoreArithmeticNs1036 H E.W.toSubring := ⟨(h0 c0 le_rfl _ (u _ (by omega))).1, (h0 c0 le_rfl _ (u _ (by omega))).2⟩
  have h_zmod_eq_hyp_30 := (convexMeasureDef_680 E γ).d.toArtinGaloisNs636
  have h_matrix_hyp_46 := (diffOnDiffProdDef E γ).d.toArtinGaloisNs636
  have h_eq_hyp_7368 := core_arithmetic_eq_lem_11810 E γ
  obtain ⟨r1, r2, matrix_linear_le_lem_238⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 h
  obtain ⟨w, m, hw, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, ⟨s, s1, w', s2, witt_subspace_eq_lem_2272⟩, g, matrixLinearDef_936, ν, hν, ⟨k, linear_recurrence_eq_lem_486, r⟩, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := schemes_curves_exists_lem_216 E γ
    (core_arithmetic_eq_lem_23120 E γ (u c2 (by omega)) (core_arithmetic_eq_of_prime_lem_4 E (Nat.coprime_of_lt_prime E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2.ne' (by omega) pr).symm) h2)
    (core_arithmetic_prop_of_ideal_lem E γ (u c1 (by omega)) h1) (by omega) c hb bs h r2 d (a _ (.inl rfl)) (a _ (.inr rfl))
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 matrixLinearDef_936
  obtain ⟨linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 linear_recurrence_eq_lem_486
  have h_step_hyp_20378 := matrix_linear_exists_lem_1462 (combinatorics_graph_eq_lem_540 (H := H) ν E.v) linear_recurrence_eq_lem_320
  have r' : ϱ⁻¹ = k⁻¹ * H.tensorPower (-ν) E.v * g⁻¹.map E.ι := inv_eq_right_inv (r ▸ matrix_linear_exists_lem_1462 (matrix_prime_eq_lem_4 E.ι g2) h_step_hyp_20378)
  obtain ⟨t, t1, t2, k₀, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := absDef E h_step_hyp_20378 (w := w) (by
    rwa [r', r, Matrix.map_mul, CoreArithmeticNs3552, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204)] at hw) γ hν linear_recurrence_eq_lem_486 rfl m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 (fun i f => f.2) (by omega)
  replace matrix_linear_le_lem_2088 := matrix_linear_le_lem_906 inf_le_left matrix_linear_le_lem_2088
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := core_arithmetic_mem_lem_852 h_zmod_eq_hyp_30 (mul_mem matrix_linear_le_lem_2088 s1)
  have sg : ∀ {M}, M ∈ G H Λ E.W.toSubring → M.map E.σ ∈ G H Λ E.W.toSubring := combinatorics_graph_mem_lem_60 (E.σ : K →+* K) h_zmod_eq_hyp_30.two (core_arithmetic_mem_lem_1062 E)
  have pl : ∀ j ∈ G H Λ (⊤ : Subring K), ConvexMeasureNs1758 E.O.toSubring E.v (ϱ⁻¹ * j.map E.ι * ϱ) 1 →
      (g * (k₀ * s))⁻¹ * j * (g * (k₀ * s)) ∈ G H Λ E.W.toSubring := fun j a b => by
    have := mul_mem (mul_mem witt_subspace_eq_lem_336 (sum_eq_lem_52 E γ hν (mul_mem (mul_mem g1 a) matrixLinearDef_936) (by
      have := b.val_lt_lem_128 (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_486) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_500)
      rw [mul_one, linear_recurrence_eq_lem_320, r', r] at this
      simpa only [inj_card_abs_le_lem, Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_320, mul_one] using this))) (mul_mem matrix_linear_le_lem_2088 s1)
    rw [Matrix.mul_inv_rev g]
    simpa only [mul_assoc] using this
  have h1 := mul_mem matrixLinearDef_936 (convex_measure_prop_lem_922 le_top (mul_mem matrix_linear_le_lem_2088 s1))
  have f : b * g = y * g * t := map_injective E.ι.injective ((IsUnit.of_mul_eq_one _ matrix_linear_le_lem_238).mul_left_cancel
    ((IsUnit.of_mul_eq_one _ h_step_hyp_20378).mul_right_cancel (show ϱ⁻¹ * Matrix.map _ _ * _ = ϱ⁻¹ * Matrix.map _ _ * _ by
      rw [Matrix.map_mul, ← mul_assoc ϱ⁻¹, mul_assoc _ (g.map _), ← r, ← h_val_hyp_172, Matrix.map_mul, Matrix.map_mul, t2, mul_assoc ϱ⁻¹ _ (_ * k),
        mul_assoc _ _ (_ * k), mul_assoc _ _ (_ * k), mul_eq_one_comm.1 h_step_hyp_20378, mul_one, ← mul_assoc (_ * g.map _), mul_assoc _ (g.map _), ← r]
      simp only [mul_assoc])))
  obtain ⟨witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46 (core_arithmetic_mem_lem_1224 E γ s1)
  have val_mem_lem_44 : CombinatoricsGraphNs4 H w' (s.map E.ι) := fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero
  refine ⟨_, h1, ⟨_, mul_mem (mul_mem witt_subspace_eq_lem_336 core_arithmetic_le_lem_1694) (sg (mul_mem (matrix_linear_le_lem_906 inf_le_left matrix_linear_lt_lem_352) s1)), ?_⟩, core_arithmetic_iff_lem_516 (A := E.O.toSubring)
    (M := (p : F) • _).1 ?_, fun j a b => pl j a (ideal_iff_lem_10.1 b), core_arithmetic_prop_lem_3218 E γ h h1 (a _ (.inl rfl)) bs ?_ y2 h_val_hyp_172 pl rfl, s.map E.ι,
    ⟨convex_measure_prop_lem_922 le_top (core_arithmetic_mem_lem_1224 E γ s1), fun j f => (val_mem_lem_44.ex h_matrix_hyp_46 (core_arithmetic_mem_lem_1224 E γ s1) j).imp fun i e => val_mem_lem_44.suppSumDef f e.1⟩, _,
    mul_mem (mul_mem (core_arithmetic_mem_lem_1224 E γ witt_subspace_eq_lem_336) (matrix_linear_le_lem_906 inf_le_left matrix_linear_mem_lem_1776)) (core_arithmetic_mem_lem_1224 E γ s1), ideal_iff_lem_10.2 ?_, ?_⟩
  · rw [← core_arithmetic_mem_lem_1306 E μ, Matrix.mul_inv_rev g, ← bs]
    simp only [mul_assoc, ← Matrix.map_mul, s2.tensorPower witt_subspace_eq_lem_2272, matrix_linear_eq_of_ideal_lem (core_arithmetic_eq_lem_15172 _ _)]
    rw [← mul_assoc b, f, mul_assoc, mul_assoc]
  · rw [r', Matrix.map_mul, mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204), ← smul_mul_assoc, ← mul_smul_comm]
    refine mul_mem (mul_mem (core_arithmetic_mem_lem_400 h_eq_hyp_7368 linear_recurrence_eq_lem_500) (core_arithmetic_iff_lem_516.2 fun i j => ?_)) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ (mul_mem matrix_linear_le_lem_2088 s1)))
    rw [ArtinGaloisNs1828.tensorPower, Matrix.smul_apply, diagonal_apply]
    split_ifs
    · rw [smul_eq_mul, ← E.val_exists_of_mvpoly_poly_lem.2.2.2.1, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]
      exact ((core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1).pow _).2 (by rw [dotProduct_neg]; have := abs_le.1 (hν i); omega)
    · simp
  · rw [Matrix.mul_inv_rev g]
    simpa only [Matrix.map_mul, mul_assoc] using mul_mem (mul_mem witt_subspace_eq_lem_336 core_arithmetic_le_lem_1694) (sg (mul_mem matrix_linear_le_lem_2088 s1))
  · have := matrix_linear_ne_zero_lem_38.val_lt_lem_128 (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ witt_subspace_eq_lem_336)) (core_arithmetic_mem_lem_400 h_eq_hyp_7368 (core_arithmetic_mem_lem_1224 E γ s1))
    rwa [mul_assoc _ (k₀.map _), ← Matrix.map_mul, matrix_prime_eq_lem_4 E.ι matrix_linear_ne_zero_lem_334] at this
  · convert matrix_linear_eventually_of_ideal_prime_lem val_mem_lem_44 witt_subspace_le_lem_560 matrix_linear_mem_lem_616 witt_subspace_eq_lem_2272 using 1
    rw [Matrix.mul_inv_rev ϱ, r', Matrix.map_mul]
    generalize k₀ * s = x at core_arithmetic_exists_lem_182
    simp only [mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι coreArithmeticDef_2204), matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 E.ι core_arithmetic_exists_lem_182)]
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
