import Proofs.CoreArithmetic.CoreArithmeticNs2980ArtinGaloisLt
import Proofs.CoreArithmetic.RCoreArithmeticEqPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open L (MatrixLinearNs2814 matrixDef_210 matrix_linear_eq_lem_8440)
open R (MatrixLinearNs540 matrix_iff_lem_24)
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open scoped Kronecker
variable {n : ℕ} {Λ : MatrixMatrixSumStruct n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : CoreArithmeticNs1920 n S}

theorem polynomialRingsDef_692 (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → matrixMatrixDef_80 Z = P' * A * P → ConvexMeasureNs1494 c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.polynomialRingsDef_692 witt_subspace_le_lem_560 κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : matrixMatrixDef_80 (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have matrix_linear_eq_lem_9940 : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, matrix_linear_eq_lem_9940]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem artin_galois_eq_lem_9362 (f : S →+* S') (h : MatrixLinearNs2814 Λ P) : MatrixLinearNs2814 Λ (P.map f) := matrix_iff_lem_24.2 (by
  ext k p; simpa [mul_apply, MatrixLinearNs540] using congrArg f (congrFun (congrFun (matrix_iff_lem_24.1 h) k) p))
abbrev CoreArithmeticNs2718 (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def WittSubspaceNs282 (P : CoreArithmeticNs1920 n S) : Matrix (CoreArithmeticNs2718 n) (CoreArithmeticNs2718 n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem core_arithmetic_eq_lem_23174 : WittSubspaceNs282 (P * Q) = WittSubspaceNs282 P * WittSubspaceNs282 Q := by simp [WittSubspaceNs282, fromBlocks_multiply, mul_kronecker_mul]
theorem core_arithmetic_eq_lem_13490 (h : P * Q = 1) : WittSubspaceNs282 P * WittSubspaceNs282 Q = 1 := by rw [← core_arithmetic_eq_lem_23174, h, WittSubspaceNs282, one_kronecker_one, fromBlocks_one]
theorem abs_lt_lem_158 (f : S →+* S') : (WittSubspaceNs282 P).map f = WittSubspaceNs282 (P.map f) := by ext (a | a) (b | b) <;> simp [WittSubspaceNs282]
theorem abs_lt_lem_432 : (WittSubspaceNs282 P)ᵀ = WittSubspaceNs282 Pᵀ := by ext (a | a) (b | b) <;> simp [WittSubspaceNs282]
theorem matrix_linear_exists_lem_1404 {A : Subring S} (h : P ∈ A.matrix) : WittSubspaceNs282 P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def matrixDef_514 := adjugate (matrix_linear_mem_lem_2370 Λ S ⊗ₖ matrix_linear_mem_lem_2370 Λ S)
variable (Λ S) in
def MatrixLinearNs298 : Matrix (CoreArithmeticNs2718 n) (CoreArithmeticNs2718 n) S := fromBlocks 0 (-(matrixDef_514 Λ S * (MatrixLinearNs540 Λ S)ᵀ * matrix_linear_mem_lem_2370 Λ S)) ((matrix_linear_mem_lem_2370 Λ S ⊗ₖ matrix_linear_mem_lem_2370 Λ S).det • MatrixLinearNs540 Λ S) 0
theorem matrix_eq_lem_1296 (f : S →+* S') : (MatrixLinearNs298 Λ S).map f = MatrixLinearNs298 Λ S' := by
  have k : f.mapMatrix (matrix_linear_mem_lem_2370 Λ S ⊗ₖ matrix_linear_mem_lem_2370 Λ S) = matrix_linear_mem_lem_2370 Λ S' ⊗ₖ matrix_linear_mem_lem_2370 Λ S' := by ext; simp [matrix_linear_mem_lem_2370]
  rw [MatrixLinearNs298, MatrixLinearNs298, matrixDef_514, matrixDef_514, ← k, ← f.map_adjugate, ← f.map_det]
  generalize matrix_linear_mem_lem_2370 Λ S ⊗ₖ matrix_linear_mem_lem_2370 Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [MatrixLinearNs540, matrix_linear_mem_lem_2370, mul_apply]
theorem det_ne_zero_lem_116 (A : Subring S) : MatrixLinearNs298 Λ S ∈ A.matrix := matrix_eq_lem_1296 (Int.castRingHom S) ▸ fun i j => intCast_mem A (MatrixLinearNs298 Λ ℤ i j)
theorem det_ne_zero_lem_24 {F : Type} [Field F] [CharZero F] (D : PolynomialRingsNs280) : (matrix_linear_mem_lem_2370 D.L F ⊗ₖ matrix_linear_mem_lem_2370 D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.det_ne_zero_lem_14 D.mem)) (pow_ne_zero _ (L.det_ne_zero_lem_14 D.mem))
theorem core_arithmetic_eq_lem_12304 (u : IsUnit (matrix_linear_mem_lem_2370 Λ S ⊗ₖ matrix_linear_mem_lem_2370 Λ S)) (h : MatrixLinearNs2814 Λ P) (e : P * Q = 1) : MatrixLinearNs298 Λ S * WittSubspaceNs282 P = WittSubspaceNs282 P * MatrixLinearNs298 Λ S := by
  have linear_recurrence_eq_lem_486 : matrix_linear_mem_lem_2370 Λ S * P = Qᵀ * matrix_linear_mem_lem_2370 Λ S := by
    nth_rewrite 2 [← h.matrix_linear_mem_lem_2370 e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have linear_recurrence_eq_lem_500 : (P ⊗ₖ P) * matrixDef_514 Λ S = matrixDef_514 Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, linear_recurrence_eq_lem_486, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, matrixDef_514, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [MatrixLinearNs298, WittSubspaceNs282, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    matrix_iff_lem_24.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, linear_recurrence_eq_lem_500, Matrix.mul_assoc _ _ P, linear_recurrence_eq_lem_486, Matrix.mul_assoc _ _ (MatrixLinearNs540 Λ S)ᵀ, ← transpose_mul,
    ← matrix_iff_lem_24.1 (h.core_arithmetic_eq_lem_90 e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem core_arithmetic_eq_lem_4148 (D : PolynomialRingsNs280) : (MatrixLinearNs298 D.L ℝ)ᵀ * WittSubspaceNs282 (D.exp_norm_exists_lem_6 D.y₀) = WittSubspaceNs282 (D.exp_norm_exists_lem_6 D.y₀) * MatrixLinearNs298 D.L ℝ := by
  have q : D.exp_norm_exists_lem_6 D.y₀ = -((matrixDef_210 D.L D.y₀)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by rw [R.idealDef_134 D.mem]; rfl
  have IsMatrixSumEqPred2 : (D.exp_norm_exists_lem_6 D.y₀)ᵀ = D.exp_norm_exists_lem_6 D.y₀ := D.mem.2.1
  have a1 : ((matrix_linear_mem_lem_2370 D.L ℝ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℝ).det • MatrixLinearNs540 D.L ℝ)ᵀ * D.exp_norm_exists_lem_6 D.y₀ =
      (D.exp_norm_exists_lem_6 D.y₀ ⊗ₖ D.exp_norm_exists_lem_6 D.y₀) * -(matrixDef_514 D.L ℝ * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by
    rw [q, show ∀ X : CoreArithmeticNs1920 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixDef_514 D.L ℝ),
      matrixDef_514, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (MatrixLinearNs540 D.L ℝ), ← matrix_iff_lem_24.1 (matrix_linear_eq_lem_8440 D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, IsMatrixSumEqPred2, transpose_transpose] at a2
  simp only [MatrixLinearNs298, WittSubspaceNs282, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def core_arithmetic_le_lem_90 (f : S →+* S') : (CoreArithmeticNs1920 n S)ˣ →* (CoreArithmeticNs1920 n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : PolynomialRingsNs280)
def CoreArithmeticNs3620 (P : (CoreArithmeticNs1920 D.n ℚ)ˣ) : Prop := (∃ N, CoreArithmeticNs3878 N P.1) ∧ ∀ l : primeDef_186 0, ∃ g k : (CoreArithmeticNs1920 D.n ℚ_[l.1.1])ˣ, MatrixLinearNs2814 D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ core_arithmetic_le_lem_90 (Rat.castHom _) P = g * k
def ConvexMeasureNs1340 (c : ℝ) := {P // CoreArithmeticNs3620 D P ∧ ∃ χ, ConvexMeasureNs1494 c ((core_arithmetic_le_lem_90 (Rat.castHom ℝ) P).1ᵀ * D.exp_norm_exists_lem_6 D.y₀ * (core_arithmetic_le_lem_90 (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem sum_eq_of_mvpoly_poly_lem (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : ConvexMeasureNs1340 D c => P.1⁻¹.1 * MatrixLinearNs540 D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := polynomialRingsDef_692 witt_subspace_le_lem_560 (CoreArithmeticNs2718 D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(MatrixLinearNs298 D.L ℝ * MatrixLinearNs298 D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (CoreArithmeticNs2718 D.n) (CoreArithmeticNs2718 D.n) ℤ =>
    (matrix_linear_mem_lem_2370 D.L ℚ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, mvpolyPolySuppDef_90⟩, χ, w⟩, rfl⟩
  have complexAnalyticDef_38 := ((witt_subspace_eq_lem_2272 _ _ c _ χ hc w).2 _ χ w).1
  have complexAnalyticDef_128 := ((witt_subspace_eq_lem_2272 _ _ _ _ _ m0 ((witt_subspace_eq_lem_2272 _ Unit _ _ _ (pow_pos hc 2) complexAnalyticDef_38).1 _ m0 (min_le_right _ _))).2 _ χ
    ((witt_subspace_eq_lem_2272 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (WittSubspaceNs282 P⁻¹.1 * MatrixLinearNs298 D.L ℚ * WittSubspaceNs282 P.1).map (Rat.castHom F) =
      WittSubspaceNs282 (core_arithmetic_le_lem_90 (Rat.castHom F) P)⁻¹.1 * MatrixLinearNs298 D.L F * WittSubspaceNs282 (core_arithmetic_le_lem_90 (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, abs_lt_lem_158, abs_lt_lem_158, matrix_eq_lem_1296]; rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = WittSubspaceNs282 P⁻¹.1 * MatrixLinearNs298 D.L ℚ * WittSubspaceNs282 P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      norm_lt_lem_68 (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := mvpolyPolySuppDef_90 ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (matrix_linear_exists_lem_1404 b') (det_ne_zero_lem_116 (Λ := D.L) _)) (matrix_linear_exists_lem_1404 b)
        rw [← one_mul (MatrixLinearNs298 _ _), ← core_arithmetic_eq_lem_13490 g.inv_mul, mul_assoc (WittSubspaceNs282 g⁻¹.1), ← core_arithmetic_eq_lem_12304 ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_24 D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (WittSubspaceNs282 g.1), ← core_arithmetic_eq_lem_23174, ← core_arithmetic_eq_lem_23174, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (core_arithmetic_eq_lem_13490 (Units.mul_inv _)) (by rw [← y, ← IsConvexMeasureExistsPred82]; ext; simp [matrixMatrixDef_80])
      (by rw [abs_lt_lem_432, ← core_arithmetic_eq_lem_23174, ← core_arithmetic_eq_lem_23174]; exact complexAnalyticDef_128) (by
        have : 0 < (D.exp_norm_exists_lem_6 D.y₀).det := D.mem.2.det_pos
        rw [WittSubspaceNs282, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (core_arithmetic_eq_lem_4148 D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [IsConvexMeasureExistsPred82, WittSubspaceNs282, MatrixLinearNs298, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (det_ne_zero_lem_24 (F := ℚ) D)]
theorem det_coprime_mem_lem (γ : matrixLinearDef_768 n) : CoreArithmeticNs3878 1 (core_arithmetic_le_lem_90 (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem core_arithmetic_mem_of_coprime_lem_4 {N : ℕ} {P : (CoreArithmeticNs1920 n ℚ)ˣ} (h : CoreArithmeticNs3878 N P.1) (l : primeDef_186 0) (c : N.Coprime l.1.1) :
    (core_arithmetic_le_lem_90 (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (core_arithmetic_le_lem_90 (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (polynomial_rings_exists_lem_14.1 (core_arithmetic_eq_lem_8622 (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(schemes_curves_iff_lem_200 h.1).1 this.1, (schemes_curves_iff_lem_200 h.1).1 this.2⟩
theorem CoreArithmeticNs3620.mul {P} (h : CoreArithmeticNs3620 D P) (γ : matrixLinearDef_768 D.n) : CoreArithmeticNs3620 D (P * core_arithmetic_le_lem_90 (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, CoreArithmeticNs3878.det_eq_of_matrix_lem_82 a (det_coprime_mem_lem γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := core_arithmetic_mem_of_coprime_lem_4 (det_coprime_mem_lem γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem ArtinGaloisStruct12 {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : MatrixLinearNs2814 D.L a.1) (d : LinearRecurrenceNs14 N a) : ∃ P, CoreArithmeticNs3620 D P ∧ LinearRecurrenceNs14 1 (a⁻¹ * artin_galois_le_lem_2710 p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ LinearRecurrenceNs14 N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.poly_tot_deg_mem_of_mvpoly_lem hp d.1
    have : ∀ (q : primeDef_186 p) (b : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)), CoreArithmeticNs816 q 1 ((N : PolynomialRingsNs402 p) • b) → CoreArithmeticNs816 q 1 ((M : PolynomialRingsNs402 p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.core_arithmetic_lt_lem_222 q d.1).ne', schemes_curves_iff_lem_200 d.1] at k
      rwa [← mul_inv_cancel₀ (K.core_arithmetic_lt_lem_222 q m0).ne', schemes_curves_iff_lem_200 m0, e]
    exact ⟨M, c, polynomial_rings_exists_lem_14.2 ⟨m0, fun q => ((polynomial_rings_exists_lem_14.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := prime_norm_eq_lem (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, matrix_linear_eq_lem_9940⟩ := PureShimura.CoreArithmeticNs2980.polynomial_rings_ne_zero_of_matrix_abs_lem B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • matrixMatrixDef_106 P * (N : ℚ)⁻¹ • matrixMatrixDef_106 Y' = 1 := by
    rw [smul_mul_smul_comm, ← matrix_eq_lem_1324, ← matrix_linear_eq_lem_9940, ← Nat.cast_pow, matrix_eq_lem_2158, K.matrix_eq_lem_350, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (CoreArithmeticNs1920 D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have deriv_norm_integral_le_lem_2 : CoreArithmeticNs3878 N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : coeff_sum_mem_lem_80 p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (coeff_sum_mem_lem_80 p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : CoreArithmeticNs1920 D.n ℚ, matrix_linear_prop_lem_860 p ((N : ℚ)⁻¹ • A) = coeff_sum_mem_lem_80 p (N : ℚ)⁻¹ • matrix_linear_prop_lem_860 p A := fun A => Matrix.ext fun i j => map_mul (coeff_sum_mem_lem_80 p) _ _
  obtain ⟨E, hE⟩ : ∃ E, matrix_linear_prop_lem_860 p (matrixMatrixDef_106 B) - (N : PolynomialRingsNs402 p) • a.1 = (N : PolynomialRingsNs402 p) ^ 2 • E :=
    ⟨coeff_sum_mem_lem_80 p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have h_step_hyp_43428 : ∀ q, CoreArithmeticNs816 q 1 E := fun q => (schemes_curves_iff_lem_200 (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := PolynomialRingsNs402 p), ← hE]; exact norm_le_lem_270.1 hB q)
  let φ : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) := (coeff_sum_mem_lem_80 p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := PureShimura.CoreArithmeticNs2980.matrix_linear_eq_lem_11146 (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (PolynomialRingsNs402 p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (artin_galois_le_lem_2710 p P₀).inv_mul)
  have k : LinearRecurrenceNs14 1 (a⁻¹ * artin_galois_le_lem_2710 p P₀) := core_arithmetic_iff_lem_510.2 fun q =>
    ⟨core_arithmetic_eq_lem_12878 ((congrArg (a⁻¹.1 * ·) (s _)).trans linear_recurrence_eq_lem_486) <| (core_arithmetic_eq_lem_18032 X).add (((polynomial_rings_exists_lem_14.1 d).2 q).2.polynomial_rings_eq_of_matrix_lem_20 (((h_step_hyp_43428 q).polynomial_rings_eq_of_matrix_lem_20 (core_arithmetic_eq_lem_18032 X)).add (core_arithmetic_eq_lem_18032 Y))),
      core_arithmetic_eq_lem_12878 ((congrArg (· * a.1) (s _)).trans (linear_recurrence_eq_lem_500.trans (sub_eq_add_neg _ _))) <| (core_arithmetic_eq_lem_18032 X').add ((core_arithmetic_eq_lem_18032 Y').polynomial_rings_eq_of_matrix_lem_20 (h_step_hyp_43428 q)).mvpoly_poly_eq_lem_14⟩
  refine ⟨P₀, ⟨⟨N, deriv_norm_integral_le_lem_2⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (core_arithmetic_mem_of_coprime_lem_4 deriv_norm_integral_le_lem_2 l (e ▸ c)).1, (core_arithmetic_mem_of_coprime_lem_4 deriv_norm_integral_le_lem_2 l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨core_arithmetic_le_lem_90 f a, core_arithmetic_le_lem_90 f (a⁻¹ * artin_galois_le_lem_2710 p P₀), artin_galois_eq_lem_9362 f h, (core_arithmetic_iff_lem_510.1 k ⟨l.1, e⟩).1, (core_arithmetic_iff_lem_510.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem genus (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) : IsPrimeExistsPred68 := fun D => by
  obtain ⟨c, hc, H⟩ := R.core_arithmetic_exists_lem_600 matrix_linear_exists_lem_470 sqrtNormIntegralDef D.n
  let ρ := core_arithmetic_le_lem_90 (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, CoreArithmeticNs3620 D P → ∃ (γ : matrixLinearDef_768 D.n) (y : ConvexMeasureNs1340 D c), y.1 = P * core_arithmetic_le_lem_90 (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (core_arithmetic_le_lem_90 (Rat.castHom ℝ) (core_arithmetic_le_lem_90 (Int.castRingHom ℚ) γ)).1 = matrixMatrixDef_80 γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, PolynomialRingsNs280.exp_norm_exists_lem_6] using w
  cases isEmpty_or_nonempty (ConvexMeasureNs1340 D c)
  · refine ⟨1, ∅, by simp, fun p N a hp artinGaloisDef_260 d => ?_⟩
    obtain ⟨a, rfl⟩ := artinGaloisDef_260.1
    obtain ⟨P, g, -⟩ := ArtinGaloisStruct12 hp artinGaloisDef_260.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : ConvexMeasureNs1340 D c => y.1⁻¹.1 * MatrixLinearNs540 D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → MatrixLinearNs2814 D.L (a.1 * b.1⁻¹).1 := fun a b e => matrix_iff_lem_24.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, MatrixLinearNs2814 D.L (ρ _).1 := fun y => artin_galois_eq_lem_9362 _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using fun y => R.core_arithmetic_eq_lem_21286 _ _ _ D.mem _ ((h1 y).matrix_linear_nonempty_lem_12 (Units.mul_inv _) D.mem)
  have polynomialRingsDef_754 := fun y => (matrix_linear_mem_lem_616 y).symm ▸ L.cont_mem_lem_18 (Y y) (mem_connectedComponentIn (matrix_linear_mem_lem_1776 y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((sum_eq_of_mvpoly_poly_lem witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 hc).prod (R.matrix_linear_eventually_of_mvpoly_poly_lem D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, matrix_linear_mem_lem_1776 y, matrix_linear_ne_zero_lem_38 y⟩)
  choose M hM using fun y : ConvexMeasureNs1340 D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp artinGaloisDef_260 d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact CoreArithmeticNs3878.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := artinGaloisDef_260.1
  obtain ⟨P, g, k⟩ := ArtinGaloisStruct12 hp artinGaloisDef_260.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : MatrixLinearNs2814 D.L (ρ _).1 := artin_galois_eq_lem_9362 _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.core_arithmetic_mem_lem_732 (h1 y) (Units.mul_inv _) D.mem (polynomialRingsDef_754 y) (e2 ▸ polynomialRingsDef_754 x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := CoreArithmeticNs3878.det_eq_of_matrix_lem_82 (hM y) (CoreArithmeticNs3878.core_arithmetic_eq_lem_90 (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.complex_analytic_iff_lem_66.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.core_arithmetic_mem_lem_570 a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.core_arithmetic_eq_lem_90 (Units.mul_inv _), fun _ => R.core_arithmetic_mem_lem_732 a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (core_arithmetic_eq_lem_8622 (det_coprime_mem_lem γ))).convexMeasureDef_16 (y := a⁻¹ * artin_galois_le_lem_2710 p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem core_arithmetic_eq_lem_12704 (matrix_linear_eq_of_det_lem : IsFinrankNatDegExistsPred4) : CoreArithmeticNs1060 := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (matrix_linear_eq_of_det_lem D 𝔱 x m).2
  obtain ⟨P, e⟩ := PureShimura.CoreArithmeticNs2980.combinatorics_graph_eq_lem_26 (f := toLin' (ad D.L ℚ (submoduleDef_248 t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => WittSubspaceNs26.matrix_linear_eq_zero_lem_812 ⟨m.1.1, m.1.2.1, fun v k => by
      rw [matrix_linear_eq_lem_8956 m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.matrix_eq_lem_1636, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
