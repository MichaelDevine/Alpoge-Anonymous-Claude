import Proofs.PolynomialRings.CoreArithmeticNs2522IdealMatrixNorm
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8
import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private core_arithmetic_eq_of_matrix_lem_360 from Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart8
open private polynomial_rings_eq_lem_2182 from Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart6

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem m)
include hs ht

private theorem polynomial_rings_eq_lem_4138 (h : MatrixLinearNs1282 Ω') {c : ℂ} (k : ∀ a, CoreArithmeticNs1748 Ω' (S a) = c * CoreArithmeticNs1748 Ω a) (a : V (Fin g)) :
    mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω') (S a) = c * ex (sym (S t) t) * mvpoly_poly_eq_lem_4 1 t (CoreArithmeticNs1748 Ω) a := by
  have e₁ := matrix_linear_eq_lem_11578 (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [matrix_linear_eq_lem_10374 h.1, matrix_linear_eq_lem_10374 h.1, matrix_linear_eq_zero_lem_1018, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  congr 1
  refine complex_analytic_exists_lem_2 (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [matrix_linear_eq_lem_10454, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, matrix_linear_eq_zero_lem_1256, matrix_linear_eq_zero_lem_214 (a := polynomial_rings_ne_zero_of_matrix_abs_lem m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem polynomial_rings_eq_lem_1824 {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem u)
    (he : S e = e + (4 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (polynomial_rings_ne_zero_of_matrix_abs_lem m) (polynomial_rings_ne_zero_of_matrix_abs_lem u) + 4 * sym (polynomial_rings_ne_zero_of_matrix_abs_lem m) (polynomial_rings_ne_zero_of_matrix_abs_lem v) + sym (polynomial_rings_ne_zero_of_matrix_abs_lem v) (polynomial_rings_ne_zero_of_matrix_abs_lem u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, matrix_linear_eq_zero_lem_1256, matrix_linear_eq_zero_lem_214 (b := t) (a := polynomial_rings_ne_zero_of_matrix_abs_lem _)]
      at e₁ ⊢
    linarith
  simp only [matrix_linear_eq_lem_4696] at key
  exact complex_analytic_exists_lem_2 _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem matrix_exists_lem_168 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0)
    (hM : polynomialRingsDef_776 g ∣ M) (h : MatrixLinearNs1282 Ω') {κ : ℂ} (e : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, convex_measure_exists_lem_240 Ω' (S a) = N *ᵥ convex_measure_exists_lem_240 z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (core_arithmetic_eq_lem_118 M l) = core_arithmetic_eq_lem_118 M l + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem m := by
  obtain ⟨T, -, core_arithmetic_eq_lem_15176⟩ := polynomial_rings_eq_lem_7380 z M₀ hM h e
  obtain ⟨P, hP⟩ := z.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := h.polynomial_rings_prop_lem_1754
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : convex_measure_exists_lem_240 Ω' (S a) = T (convex_measure_exists_lem_240 z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, suppCoeffDef 2 z.Ω a = c • suppCoeffDef 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_15176 (convex_measure_exists_lem_240 z.Ω a)
    rw [z.absDef_314.complex_analytic_eq_lem_190, h.complex_analytic_eq_lem_190, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (torus_fourier_ne_zero_lem_4 _)]⟩
  have det_eq_lem_278 {W : Matrix (Fin g) (Fin g) ℂ} (hW : MatrixLinearNs1282 W) (a) : suppCoeffDef 2 W ((2 : ℝ)⁻¹ • a) = core_arithmetic_nonempty_lem 2 W a := funext fun b => by
    rw [witt_subspace_ne_zero_lem_248 hW, CoreArithmeticNs1168.K.suppCoeffDef, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (core_arithmetic_eq_lem_118 M l) = core_arithmetic_eq_lem_118 M l + (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • core_arithmetic_eq_lem_118 M l)
    rw [map_smul, det_eq_lem_278 z.absDef_314, det_eq_lem_278 h] at hc
    have c₀ : c ≠ 0 := fun q => abs_ne_zero_lem_314 z.absDef_314 even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [polynomial_rings_eq_lem_2182 z.absDef_314 h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (convex_measure_exists_lem_356 h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := core_arithmetic_eq_of_matrix_lem_360 z.absDef_314 h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, matrix_linear_eq_lem_10454]; ring) (fun _ _ _ => by simp [matrix_linear_eq_lem_5380, mul_sub])
    (fun _ _ _ => by simp only [map_add, matrix_linear_eq_lem_9632]; ring) fun _ _ _ => by simp [matrix_linear_eq_lem_7888, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (norm_eq_zero_lem_8 (N := B.flip b) fun l =>
    LinearMap.congr_fun (norm_eq_zero_lem_8 (N := B (polynomial_rings_ne_zero_of_matrix_abs_lem l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem artin_galois_eq_lem_4056 {L : Type} [Field L] [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : polynomialRingsDef_776 g ∣ M) (h : MatrixLinearNs1282 Ω') {κ : ℂ} (e : matrixMatrixDef_44 M z.Ω = κ • matrixMatrixDef_44 M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, core_arithmetic_nonempty_lem M z.Ω a = κ • core_arithmetic_nonempty_lem M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := matrix_exists_lem_168 z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.absDef_314.matrix_linear_exists_of_matrix_lem_30 h S.toLinearMap N hN hs fun l => by
    simpa only [core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have statement_type_bridge := (z.absDef_314.matrix_linear_iff_lem_12 h M₀ κ).1 (funext fun b => by
    simpa [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem, matrixMatrixDef_44] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (core_arithmetic_eq_lem_118 M l)) (core_arithmetic_eq_lem_118 M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 z.absDef_314 even_two two_ne_zero (core_arithmetic_eq_lem_118 M l))
    rw [witt_subspace_ne_zero_lem_248 z.absDef_314, mvpoly_poly_eq_lem_4] at hb
    replace hb := right_ne_zero_of_mul hb
    have artin_galois_le_lem_2990 : IsConvexMeasureExistsPred2 b = (2 * j : ℝ) • core_arithmetic_eq_lem_118 M (up b) := by
      rw [witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : core_arithmetic_eq_lem_118 M l + IsConvexMeasureExistsPred2 b = core_arithmetic_eq_lem_118 M (l + (2 * j : ℤ) • up b) := by
      rw [artin_galois_le_lem_2990, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := polynomial_rings_eq_lem_4138 (S := S.toLinearMap) hs hw h hc 0
    have e₂ := polynomial_rings_eq_lem_1824 (S := S.toLinearMap) hs hm (witt_eq_of_prime_lem_20 b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, artin_galois_le_lem_2990, map_smul, core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_1018, Int.cast_natCast]
      module)
    have e₃ : CoreArithmeticNs1748 z.Ω (core_arithmetic_eq_lem_118 M _) = _ := statement_type_bridge (l + (2 * j : ℤ) • up b)
    simp only [map_zero, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul, zero_add] at e₁
    rw [← core_arithmetic_eq_lem_118, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, witt_subspace_ne_zero_lem_248 z.absDef_314, witt_subspace_ne_zero_lem_248 h, witt_eq_of_prime_lem_20, smul_eq_mul]
  exact ((congrArg (κ * ·) (polynomial_rings_eq_lem_4138 (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem polynomial_rings_iff_of_mvpoly_poly_lem_26 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : CoreArithmeticNs3768 g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : polynomialRingsDef_776 g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω')
    (hy : PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω)) (hy' : PolynomialRingsRepresentsNs i y (matrixDef_668 M Ω'))
    {G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (matrixDef_362 M Ω z) G = 0) ↔ ∀ z, eval (matrixDef_362 M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : MatrixLinearNs1568 (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = coreArithmeticDef_2526 b := by
    rw [map_pow, hζ, coreArithmeticDef_2526, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, artinGaloisDef_132, IsConvexMeasureExistsPred2]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : MatrixLinearNs1282 W) {κ : ℂ} (e : matrixDef_668 M W = κ • (i ∘ y)) :
      matrixMatrixDef_44 M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [core_arithmetic_eq_lem_9660 hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, matrixMatrixDef_44, mul_div_cancel_left₀ _ (show coreArithmeticDef_2526 b ≠ 0 from torus_fourier_ne_zero_lem_4 _)]
  obtain ⟨κ, inf_place_fld_8, e⟩ := hy
  obtain ⟨κ', h_step_hyp_24780, e'⟩ := hy'
  have statement_type_bridge : matrixMatrixDef_44 M Ω = (κ / κ') • matrixMatrixDef_44 M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ h_step_hyp_24780]
  obtain ⟨T, hT⟩ := artin_galois_eq_lem_4056 ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, inf_place_fld_8, null h e⟩ M₀ h₄ hM h' statement_type_bridge
  have key (a) : eval (matrixDef_362 M Ω (convex_measure_exists_lem_240 Ω a)) G = 0 ↔ eval (matrixDef_362 M Ω' (convex_measure_exists_lem_240 Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := convex_measure_eq_lem_4886 (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := convex_measure_eq_lem_4886 (M := M) h' (T a)
    have e₁ : matrixDef_362 M Ω (convex_measure_exists_lem_240 Ω a) = (d * (κ / κ') / d') • matrixDef_362 M Ω' (convex_measure_exists_lem_240 Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show core_arithmetic_nonempty_lem M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, mvpoly_poly_eq_lem_864 hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero inf_place_fld_8 h_step_hyp_24780)) d₀'))]
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  obtain ⟨P', hP'⟩ := h'.polynomial_rings_prop_lem_1754
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (matrixDef_362 M Ω' z) G = 0)).symm)

end CoreArithmeticNs2522
