import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.MatrixLinear.TCount2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs160
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 matrix_linear_mem_lem_2632)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 mvpoly_poly_eq_lem_28 finrank_submodule_matrix_exists_lem count_2)
variable {n : ℕ} {D : PolynomialRingsNs280} {U W : MatrixLinearNs1520 D.n} {x y w z : IsPolynomialRingsEqPred490 D.n ℝ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} {t : IsPolynomialRingsEqPred490 D.n ℤ} {γ : matrixLinearDef_768 D.n}

theorem card_abs_le_lem_106 (A : CoreArithmeticNs1920 n ℤ) : (matrixMatrixDef_80 A).trace = (A.trace : ℤ) := by simp [trace, matrixMatrixDef_80]
theorem abs_le_of_matrix_lem_44 {A B : CoreArithmeticNs1920 n ℤ} {a b : ℝ} (h : ∀ i j, |(A i j : ℝ)| ≤ a) (k : ∀ i j, |(B i j : ℝ)| ≤ b) (i j : Fin n) :
    |((A * B) i j : ℝ)| ≤ Fintype.card (Fin n) * (a * b) := MatrixLinearNs790.Z.card_abs_sum_le_lem_2 (h i) fun l => k l j
theorem IsMatrixSumEqPred2 (h : y ∈ D.X) : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h).1
theorem IsIdealAbsExistsPred (s1 : MatrixLinearNs2372.ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) : IsAbsExistsPred92 := fun D P P' c hc => by
  obtain ⟨C, H⟩ := mvpoly_poly_eq_lem_28 (κ := Fin D.n) s1 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 hc
  obtain ⟨p, hp⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P'.1 q.1 q.2 : ℝ)|
  obtain ⟨p', hp'⟩ := Finite.exists_le fun q : Fin D.n × Fin D.n => |(P⁻¹.1 q.1 q.2 : ℝ)|
  refine ⟨Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * (p * (C * 2)) * p'),
    fun x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j => ?_⟩
  have b := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : matrixLinearDef_768 D.n) (Z : CoreArithmeticNs1920 D.n ℝ), matrixMatrixDef_80 γ.1 * (matrixMatrixDef_80 γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show matrixMatrixDef_80 γ.1 * matrixMatrixDef_80 γ⁻¹.1 = 1 from (matrix_linear_eq_lem_8980 γ).1, one_mul]
    change (matrixMatrixDef_80 P.1)ᵀ * _ * matrixMatrixDef_80 P.1 * _ = ((matrixMatrixDef_80 P'.1)ᵀ * _ * matrixMatrixDef_80 P'.1 * _)ᵀ
    simp only [matrix_eq_lem_2440, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, IsMatrixSumEqPred2 hx', mul_assoc]
    rw [← mul_assoc (D.exp_norm_exists_lem_6 x), ← e, mul_assoc]) (by
    rw [← matrix_eq_lem_2440, card_abs_le_lem_106, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := abs_le_of_matrix_lem_44 (B := P⁻¹.1) (abs_le_of_matrix_lem_44 (A := P'.1) (fun i j => hp (i, j)) b) (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  exact this.trans_eq (by ring)

theorem all {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} (h : ∀ i, matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1)) ∈ W) (w : IsPolynomialRingsEqPred490 n ℝ) : w ∈ W := by
  rw [pi_eq_sum_univ' w]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  convert h i using 1
  funext j; simp only [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Pi.single_apply]; split_ifs <;> simp
theorem separable_eq_lem_16 (v : CoreArithmeticNs1920 n ℤ) (a : IsPolynomialRingsEqPred490 n ℤ) : matrixMatrixDef_80 v *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ a)) := by
  funext i; simp [matrixMatrixDef_80, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct]
theorem suppSumDef (h : ∀ i, submoduleDef_248 (v *ᵥ Pi.single i 1) ∈ W) (w : IsPolynomialRingsEqPred490 D.n ℝ) : matrixMatrixDef_80 v *ᵥ w ∈ matrixLinearDef_666 W :=
  all (W := (matrixLinearDef_666 W).comap (matrixMatrixDef_80 v).mulVecLin) (fun i => by
    rw [Submodule.mem_comap, mulVecLin_apply, separable_eq_lem_16]; exact submodule_iff_lem_144 (h i)) w
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (o : D.ArtinGaloisNs1668 U y) (m : w ∈ matrixLinearDef_666 U) (k : ∀ z ∈ matrixLinearDef_666 U, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = 0) : w = 0 := by_contra fun ne => by
  have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1).dotProduct_mulVec_pos ne
  rw [star_trivial, matrix_linear_mem_lem_2632, k _ (WittSubspaceNs26.submodule_mem_lem_222 o m), neg_zero] at this
  exact this.false
section
variable (p : D.MatrixLinearNs80 U N v)
include p
theorem tensorLiouvilleDef_20 : (0 : ℝ) < N := Nat.cast_pos.2 p.1
theorem submoduleAbsDef_2 (w : IsPolynomialRingsEqPred490 D.n ℝ) : matrixMatrixDef_80 v *ᵥ w ∈ matrixLinearDef_666 U := suppSumDef (fun _ => (p.2 _).1) w
theorem core_arithmetic_eq_lem_192 (w : IsPolynomialRingsEqPred490 D.n ℝ) (hz : z ∈ matrixLinearDef_666 U) : (matrixMatrixDef_80 v *ᵥ w) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = N * (w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z) := by
  rw [eq_comm, ← sub_eq_zero, ← smul_eq_mul, ← smul_dotProduct, ← sub_dotProduct]
  refine all (W := LinearMap.ker ((dotProductBilin ℝ ℝ).flip (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z) ∘ₗ ((N : ℝ) • LinearMap.id - (matrixMatrixDef_80 v).mulVecLin)))
    (fun i => ?_) w
  change ((N : ℝ) • matrix_linear_prop_of_prime_lem_26 _ - matrixMatrixDef_80 v *ᵥ _) ⬝ᵥ _ = 0
  rw [separable_eq_lem_16, show ∀ a b : IsPolynomialRingsEqPred490 D.n ℚ, (N : ℝ) • matrix_linear_prop_of_prime_lem_26 a - matrix_linear_prop_of_prime_lem_26 b = matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • a - b) from fun a b => funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]]
  exact WittSubspaceNs26.submodule_mem_lem_98 (dotProductBilin ℝ ℝ (matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (Pi.single i 1) - submoduleDef_248 (v *ᵥ Pi.single i 1))) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin) ⊥
    (fun b m => (Submodule.mem_bot ℝ).2 ((WittSubspaceNs26.matrix_linear_mem_lem_958 _ b).trans (by rw [(p.2 _).2 b m, Rat.cast_zero]))) hz
variable (o : D.ArtinGaloisNs1668 U y)
include o
theorem core_arithmetic_ne_zero_lem_70 (m : w ∈ matrixLinearDef_666 U) : matrixMatrixDef_80 v *ᵥ w = (N : ℝ) • w := sub_eq_zero.1 (polynomial_rings_dvd_of_mvpoly_poly_lem o (sub_mem (submoduleAbsDef_2 p w) (Submodule.smul_mem _ _ m))
  fun _ k => by rw [sub_dotProduct, core_arithmetic_eq_lem_192 p w k, smul_dotProduct, smul_eq_mul, sub_self])
theorem matrix_linear_le_lem_512 : (matrixMatrixDef_80 v)ᵀ * D.exp_norm_exists_lem_6 y = D.exp_norm_exists_lem_6 y * matrixMatrixDef_80 v := mvpoly_poly_coeff_eq_lem_76 fun a b => by
  have k : ∀ a b, N * (a ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrixMatrixDef_80 v *ᵥ b) = (matrixMatrixDef_80 v *ᵥ a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrixMatrixDef_80 v *ᵥ b := fun a b => by
    rw [matrix_linear_mem_lem_2632, matrix_linear_mem_lem_2632, core_arithmetic_eq_lem_192 p a (WittSubspaceNs26.submodule_mem_lem_222 o (submoduleAbsDef_2 p b)), mul_neg]
  have s : ∀ a b, a ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ b = b ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, IsMatrixSumEqPred2 o.1, dotProduct_comm]
  refine mul_left_cancel₀ (tensorLiouvilleDef_20 p).ne' ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k, dotProduct_mulVec a, vecMul_transpose, s _ b, k, s]
theorem core_arithmetic_iff_lem_736 : (((v * v).trace : ℤ) : ℝ) ≤ (D.n * N ^ 2 + 1 : ℕ) := by
  have q : matrixMatrixDef_80 v * matrixMatrixDef_80 v = (N : ℝ) • matrixMatrixDef_80 v := Matrix.ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, core_arithmetic_ne_zero_lem_70 p o (submoduleAbsDef_2 p _), smul_mulVec]
  have := finrank_submodule_matrix_exists_lem (P := (N : ℝ)⁻¹ • matrixMatrixDef_80 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ (tensorLiouvilleDef_20 p).ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ (tensorLiouvilleDef_20 p), Fintype.card_fin] at this
  rw [← card_abs_le_lem_106, matrix_eq_lem_2440, q, trace_smul, smul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left this (tensorLiouvilleDef_20 p).le]
theorem computable_le_lem_16 (h : ∀ i, submoduleDef_248 (v *ᵥ Pi.single i 1) ∈ W) : U ≤ W := fun _ m =>
  matrix_linear_iff_lem_854.1 (((matrixLinearDef_666 W).smul_mem_iff (tensorLiouvilleDef_20 p).ne').1 (core_arithmetic_ne_zero_lem_70 p o (submodule_iff_lem_144 m) ▸ suppSumDef h _))
end
theorem combinatoricsGraphDef_12 {s C : ℝ} {m : ℕ} (h : s ≤ C * m) : s ≤ (⌈C⌉₊ * m : ℕ) :=
  h.trans (Nat.cast_mul (α := ℝ) _ m ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil C) m.cast_nonneg)
theorem abs_exists_lem_68 (artin_galois_le_lem_820 : IsAbsExistsPred70) (P : matrixLinearDef_768 D.n) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ U y N, D.PolynomialRingsNs6 P c y → D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U N →
    MatrixLinearNs1724 U (C * N ^ 2) ∧ ∃ v, D.MatrixLinearNs80 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  obtain ⟨C, H⟩ := artin_galois_le_lem_820 D P c hc
  refine ⟨⌈C⌉₊, fun U y N r o d => ?_⟩
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' := fun i j => combinatoricsGraphDef_12 (m := N ^ 2) ((b i j).trans_eq (by rw [Nat.cast_pow]))
  refine ⟨computable_le_lem_16 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i

theorem mvpoly_poly_coeff_ne_zero_lem_2 (a : MatrixLinearNs946 D U t x) : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 := a.2 _ a.1 (matrix_linear_eq_zero_lem_986 _)
theorem matrix_linear_eq_lem_3362 (val_fld_3436 : F.MatrixLinearNs2856) (o : D.ArtinGaloisNs1668 U y) (m : x ∈ D.submoduleAbsDef U y) (a : MatrixLinearNs946 D U t x) (b : MatrixLinearNs946 D U t y) : x = y := by
  let Z := U ⊓ Submodule.comap (ad D.L ℚ (submoduleDef_248 t)).mulVecLin ⊥
  have z : ∀ w ∈ Z, ad D.L ℚ (submoduleDef_248 t) *ᵥ w = 0 := fun _ => And.right
  have h : ∀ w ∈ Z, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 w = 0 := fun w k => b.2 w k.1 (by rw [matrix_eq_lem_1910, z w k, neg_zero])
  have e := ((val_fld_3436 D ⊥ y (WittSubspaceNs26.submodule_eq_zero_lem_40 o.1)).2.1 Z ⟨o.1, fun u k w l => ⟨o.2.1 u k.1 w l.1, (matrix_linear_eq_lem_128 _ _ _).trans (by
      rw [z u k, z w l, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero])⟩, fun w k => by rw [h w k]; exact zero_mem _⟩
    fun _ k => ⟨k.1, WittSubspaceNs26.submodule_iff_lem_134 bot_le k.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun w k => by
      have := matrix_linear_eq_lem_10982 o.1 k.2
      rw [show ad D.L ℝ y *ᵥ w = 0 from matrix_linear_mem_of_submodule_lem_232 (W := ⊥) h w k.1, mulVec_zero, zero_eq_neg] at this
      exact this ▸ zero_mem _))
  refine sub_eq_zero.1 ((submodule_iff_lem_198 (W := ⊥)).2 (fun w (k : w = 0) => k ▸ funext fun _ => Rat.cast_zero)
    (e.ge ⟨m.1, submodule_eq_lem_226.ge ⟨m.2, submodule_matrix_iff_lem_6.2 ?_⟩⟩).2)
  rw [← matrix_eq_lem_2154, mulVec_sub, matrix_eq_lem_1910 _ x, matrix_eq_lem_1910 _ y, mvpoly_poly_coeff_ne_zero_lem_2 a, mvpoly_poly_coeff_ne_zero_lem_2 b, sub_self]
  exact zero_mem _
theorem matrix_linear_eq_zero_lem_1554 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (a : MatrixLinearNs946 D U t x) : MatrixLinearNs946 D (U.map (submoduleDef_162 γ).mulVecLin) (γ.1 *ᵥ t) (arithmeticAction γ x) := by
  refine ⟨⟨_, a.1, (matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, ?_⟩
  rintro _ ⟨b, m, rfl⟩ e
  rw [matrix_linear_eq_of_matrix_lem_974] at e
  have e' : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 b = 0 := a.2 b m (by
    rw [← one_mulVec (ad D.L ℚ b *ᵥ _), ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 h) b (submoduleDef_248 t)).trans e, mulVec_zero])
  rw [CoreArithmeticNs3214, mulVecLin_apply, WittSubspaceNs26.matrix_eq_lem_522, WittSubspaceNs26.matrix_linear_eq_lem_8040]
  exact (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 h) x (matrix_linear_prop_of_prime_lem_26 b)).symm.trans (by rw [e', mulVec_zero])
theorem matrix_linear_eq_zero_lem_1236 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : (matrixMatrixDef_80 γ.1)ᵀ * D.exp_norm_exists_lem_6 (arithmeticAction γ x) = D.exp_norm_exists_lem_6 x * matrixMatrixDef_80 γ⁻¹.1 := by
  change (artinGaloisDef_1108 ℝ γ)ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L (artinGaloisDef_1108 ℝ γ *ᵥ x)) = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L x) * artinGaloisDef_1108 ℝ γ⁻¹
  rw [MatrixLinearNs2814.matrixDef_210 (matrix_linear_eq_lem_11240 h) (matrix_linear_eq_lem_8980 γ).1, mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, det_ne_zero_lem_166 h]
theorem mvpolyPolySumDef_28 (h : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0) : (matrixMatrixDef_80 (ad D.L ℤ t))ᵀ * D.exp_norm_exists_lem_6 x = D.exp_norm_exists_lem_6 x * matrixMatrixDef_80 (-ad D.L ℤ t) := by
  have c : Commute (ad D.L ℝ x) (ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t))) := sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, h, sum_eq_zero_lem_176])
  have e : matrixMatrixDef_80 (ad D.L ℤ t) = ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t)) := by
    rw [matrix_eq_lem_2154, matrix_iff_lem_144]; exact Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  rw [show matrixMatrixDef_80 (-ad D.L ℤ t) = -matrixMatrixDef_80 (ad D.L ℤ t) from Matrix.ext fun _ _ => Int.cast_neg _, e, PolynomialRingsNs280.exp_norm_exists_lem_6, neg_mul_neg, mul_neg,
    ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, mul_assoc, mul_assoc,
    ((Commute.one_left _).add_left ((c.pow_left 2).smul_left (2 : ℝ))).eq]

open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
theorem matrix_linear_le_lem_2088 (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (prod_mem_of_submodule_lem_12 : IsMvpolyPolyExistsPred266) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (bs : IsAbsExistsPred92) :
    PolynomialRingsNs1402 := fun D P P' c hc => by
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_2338 D
  obtain ⟨C1, h1⟩ := abs_exists_lem_68 artin_galois_le_lem_820 P hc
  obtain ⟨ArtinGaloisNs674, h2⟩ := abs_exists_lem_68 artin_galois_le_lem_820 P' hc
  obtain ⟨MatrixLinearNs1582, h3⟩ := bs D P P' c hc
  obtain ⟨PolynomialRingsNs1868, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 ((2 * (C ArtinGaloisNs674 * .X ^ 2 + C ⌈PolynomialRingsNs1868⌉₊ * (.X + 1) + C ⌈MatrixLinearNs1582⌉₊ * (C D.n * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U X Y r convexMeasureDef_126 d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, core_arithmetic_eq_lem_3926, -⟩ := core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1
  obtain ⟨N, nb, mvpoly_poly_tot_deg_le_lem_236⟩ := (ha (D.cen U) _ ((ha U _ (h1 U y X r convexMeasureDef_126.1 d).1).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2).1 y core_arithmetic_eq_lem_3926
  obtain ⟨v, coreArithmeticDef_584⟩ := ((core_arithmetic_le_lem_6338 D _ y core_arithmetic_eq_lem_3926).2.1 N).1 mvpoly_poly_tot_deg_le_lem_236
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (ArtinGaloisNs674 * X ^ 2 + ⌈PolynomialRingsNs1868⌉₊ * (Y + 1) + ⌈MatrixLinearNs1582⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : IsPolynomialRingsEqPred490 D.n ℝ) => ∃ V t, D.ArtinGaloisNs1668 V p ∧ D.MatrixLinearNs80 V X (of fun i j => d (0, i, j)) ∧
      MatrixLinearNs946 D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - matrixMatrixDef_80 (of fun i j => d (2, i, j)) *ᵥ y ∈ matrixLinearDef_666 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ ⟨V', t', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
    obtain rfl := le_antisymm (computable_le_lem_16 a2 a1 fun _ => (polynomial_rings_eq_lem_4406.2 _).1) (computable_le_lem_16 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (matrix_inj_exists_lem D.mem
      (by rw [matrix_iff_lem_144, matrix_iff_lem_144, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690] : ad D.L ℚ (submoduleDef_248 t) = ad D.L ℚ (submoduleDef_248 t'))) i)
    refine matrix_linear_eq_lem_3362 val_fld_3436 mvpoly_poly_eq_lem_1986 ⟨a1.1, ((matrixLinearDef_666 V).smul_mem_iff (tensorLiouvilleDef_20 coreArithmeticDef_584).ne').1 ?_⟩ a3 polynomial_rings_eq_lem_3516
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem polynomial_rings_le_lem_1056 core_arithmetic_le_lem_4402)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((C1 * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_step_hyp_9448 := ((val_fld_3436 D U y convexMeasureDef_126.1).1 x m).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g h_step_hyp_9448).1
  obtain ⟨-, v', h_mem_hyp_598, mvpoly_poly_eq_lem_1986⟩ := h2 _ _ X r' o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)
  have p' := matrix_linear_eq_zero_lem_1554 g pi
  have polynomial_rings_eq_lem_4406 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (mvpolyPolySumDef_28 (mvpoly_poly_coeff_ne_zero_lem_2 p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ γ.1 *ᵥ t = matrixLinearDef_2 D t t := by
      conv_rhs => rw [matrixLinearDef_2, ← det_ne_zero_lem_166 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← matrix_linear_eq_lem_12614, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have polynomial_rings_eq_lem_3516 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [matrix_eq_lem_2440, matrix_eq_lem_2440, transpose_mul, mul_assoc, matrix_linear_eq_zero_lem_1236 g, ← mul_assoc, matrix_linear_le_lem_512 coreArithmeticDef_584 (core_arithmetic_le_lem_6338 D U x h_step_hyp_9448).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (mvpoly_poly_coeff_eq_lem_76 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_mem_lem_2632, matrix_linear_mem_lem_2632, WittSubspaceNs26.matrix_linear_eq_lem_5012 core_arithmetic_eq_lem_3926 m.2 (submoduleAbsDef_2 coreArithmeticDef_584 b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact core_arithmetic_iff_lem_736 coreArithmeticDef_584 core_arithmetic_eq_lem_3926)
  refine CoreArithmeticNs2740 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_mem_hyp_598, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(mvpoly_poly_eq_lem_1986 i j).trans (Nat.cast_le.2 (by omega)), (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_4406 i j)).trans (Nat.cast_le.2 (by omega)),
      (combinatoricsGraphDef_12 (polynomial_rings_eq_lem_3516 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := core_arithmetic_ne_zero_lem_70 coreArithmeticDef_584 core_arithmetic_eq_lem_3926 hz
    rw [mulVec_sub, polynomial_rings_dvd_of_mvpoly_poly_lem core_arithmetic_eq_lem_3926 (submoduleAbsDef_2 coreArithmeticDef_584 u) fun z k => (core_arithmetic_eq_lem_192 coreArithmeticDef_584 u k).trans (mul_eq_zero_of_right _
      (((prod_mem_of_submodule_lem_12 D).2 y convexMeasureDef_126.1.1).2.2 U ((val_fld_3346 D U y).2 convexMeasureDef_126).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • matrixMatrixDef_80 γ.1 *ᵥ x - matrixMatrixDef_80 (γ.1 * v) *ᵥ y ∈ _
    rw [matrix_eq_lem_2440, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact WittSubspaceNs26.matrix_linear_mem_lem_124 (Submodule.smul_mem _ _ (add_mem m.2 hu))

theorem val_eq_lem_8 {V : MatrixLinearNs1520 D.n} (o : D.ArtinGaloisNs1668 U x) (hy : y ∈ D.X) (hm : U ≤ D.submoduleDef_14 y) (m : x - y ∈ matrixLinearDef_666 U) (a : D.ConvexMeasureNs1540 V x)
    (b : ∀ u ∈ V, ∀ u' ∈ V, ad D.L ℚ u *ᵥ u' ∈ D.submoduleDef_14 x) : D.ConvexMeasureNs1540 (U ⊔ V ⊓ matrixLinearDef_916 D U U) y ∧
      ∀ u ∈ U ⊔ V ⊓ matrixLinearDef_916 D U U, ∀ u' ∈ U ⊔ V ⊓ matrixLinearDef_916 D U U, ad D.L ℚ u *ᵥ u' ∈ D.submoduleDef_14 y := by
  have key : ∀ W, U ≤ W → (∀ u ∈ V ⊓ matrixLinearDef_916 D U U, ∀ u' ∈ V ⊓ matrixLinearDef_916 D U U, ad D.L ℚ u *ᵥ u' ∈ W) →
      ∀ u ∈ U ⊔ V ⊓ matrixLinearDef_916 D U U, ∀ u' ∈ U ⊔ V ⊓ matrixLinearDef_916 D U U, ad D.L ℚ u *ᵥ u' ∈ W := fun W l k u p u' p' => by
    obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 p
    obtain ⟨c', hc', e', matrix_linear_eq_zero_lem_1192, rfl⟩ := Submodule.mem_sup.1 p'
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, matrix_eq_lem_1910 e c']
    exact add_mem (l (add_mem (o.2.1 c hc c' hc') (submodule_iff_lem_46.1 matrix_linear_eq_zero_lem_1192.2 c hc)))
      (add_mem (l (neg_mem (submodule_iff_lem_46.1 he.2 c' hc'))) (k e he e' matrix_linear_eq_zero_lem_1192))
  refine ⟨⟨hy, key _ le_sup_left fun u p u' p' => Submodule.mem_sup_right ⟨a.2.1 u p.1 u' p'.1, submodule_iff_lem_46.2 fun c k => ?_⟩, ?_⟩,
    key _ hm fun u p u' p' => (sInf_le ⟨(matrix_linear_eq_lem_13516 hy).2.1, ?_⟩ : D.submoduleDef_14 x ≤ D.submoduleDef_14 y) (b u p.1 u' p'.1)⟩
  · rw [matrix_linear_eq_lem_128, matrix_eq_lem_1910 u]
    exact add_mem (submodule_iff_lem_46.1 p'.2 _ (submodule_iff_lem_46.1 p.2 c k)) (neg_mem (submodule_iff_lem_46.1 p.2 _ (submodule_iff_lem_46.1 p'.2 c k)))
  · rw [← sub_sub_cancel x y]
    refine sub_mem (WittSubspaceNs26.submodule_iff_lem_134 le_sup_right (submodule_eq_lem_226.ge ⟨a.2.2, matrix_linear_iff_lem_1258.2 fun φ => submodule_iff_lem_46.2 fun c k => ?_⟩))
      (WittSubspaceNs26.submodule_iff_lem_134 le_sup_left m)
    rw [matrix_eq_lem_1910, ← submodule_mem_lem_92]
    exact neg_mem (matrix_linear_iff_lem_1258.1 (o.2.2 c k) φ)
  · rw [← sub_add_cancel x y]
    exact add_mem (WittSubspaceNs26.submodule_iff_lem_134 hm m) (matrix_linear_eq_lem_13516 hy).2.2

theorem matrix_linear_prop_lem_1706 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) : MatrixLinearNs2380 := fun D => by
  obtain ⟨c, PP, hc, R⟩ := matrix_linear_exists_lem_470 D
  obtain ⟨a, ha⟩ := matrix_linear_le_lem_2338 D
  choose C1 h1 using fun P : matrixLinearDef_768 D.n => abs_exists_lem_68 artin_galois_le_lem_820 P hc
  obtain ⟨k, hk⟩ := polynomialRingsDef_2 ((((C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a + C (PP.sup C1) * .X ^ 2 + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U y x X N₁ o hm m d artinGaloisDef_132 => ?_⟩
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g ((val_fld_3436 D U y o).1 x m).1).1
  have e := (complex_analytic_eq_lem_634 D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [WittSubspaceNs26.matrix_linear_eq_lem_8040] at e
  obtain ⟨V, a1, a2, d'⟩ := (((matrix_linear_eq_lem_12402 D).2 x m.1).2 N₁ artinGaloisDef_132).1 γ hγ
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := val_eq_lem_8 o' (WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 g o.1) (e ▸ Submodule.map_mono hm) ((WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have l := Finset.le_sup (f := C1) hP
  have s1 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ X r o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g d)).1 (by gcongr; omega)
  have s2 := mono (Y := PP.sup C1 * (X + N₁) ^ 2) (h1 P _ _ N₁ r (abelian_heights_eq_lem_404 a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, deriv_norm_integral_le_lem_2⟩ := (ha _ _ (abs_eq_lem_14 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (abelian_heights_eq_lem_404 mvpoly_poly_eq_lem_1986)
  have := (((matrix_linear_eq_lem_12402 D).2 _ mvpoly_poly_eq_lem_1986.1).2 N ⟨_, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, deriv_norm_integral_le_lem_2⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248] at this
  exact ⟨N, this, nb.trans (hk _)⟩

end PureShimura.MatrixLinearNs806.MatrixLinearNs160
