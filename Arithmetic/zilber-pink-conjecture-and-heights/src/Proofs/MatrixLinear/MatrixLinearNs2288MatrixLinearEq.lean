import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2
import Proofs.MatrixLinear.ArtinGaloisNs2422CoreArithmeticLe
import Proofs.MatrixLinear.LMatrixLinearNs1762

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.MatrixLinearNs2288
open Module Matrix PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.ArtinGaloisNs1886

variable {n m : ℕ}
theorem matrix_linear_eq_of_inj_lem_58 {R : Type} [CommRing R] {φ : CombinatoricsGraphNs978 n m R} (h : Function.Injective φ.mulVec) {A B : CoreArithmeticNs1920 m R} (e : φ * A = φ * B) :
    A = B := ext_iff_mulVec.2 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])

theorem matrix_linear_eq_lem_1280 {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {φ : CombinatoricsGraphNs978 n m ℤ} (h : ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ) (R : Type)
    [CommRing R] (x : IsPolynomialRingsEqPred490 m R) :
    φ.map (Int.cast : ℤ → R) * ad L' R x = ad L R (φ.map Int.cast *ᵥ x) * φ.map (Int.cast : ℤ → R) := by
  have e : ∀ i, φ.map (Int.cast : ℤ → R) * matrixDef_478 L' R (Pi.single i 1) =
      matrixDef_478 L R (φ.map Int.cast *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → R) := fun i => by
    have := congrArg (·.map (Int.castRingHom R)) (h (Pi.single i 1))
    simp only [Matrix.map_mul, ArtinGaloisNs2422.matrix_sum_eq_lem_132] at this
    have s : Int.castRingHom R ∘ (Pi.single i 1 : IsPolynomialRingsEqPred490 m ℤ) = Pi.single i 1 := funext fun k => by simp [Pi.single_apply]
    rw [s, show Int.castRingHom R ∘ (φ *ᵥ Pi.single i 1) = φ.map Int.cast *ᵥ Pi.single i 1 from funext fun k => by simp] at this
    exact this
  rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, e]

theorem polynomial_rings_ne_zero_of_matrix_abs_lem {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} (h : D.Sub U) : ∃ (m : ℕ) (L : MatrixMatrixSumStruct m) (φ : CombinatoricsGraphNs978 D.n m ℤ), Function.Injective φ.mulVec ∧
    (∀ x, φ * ad L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧ ∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := by
  let ι : IsPolynomialRingsEqPred490 D.n ℤ →ₗ[ℤ] IsPolynomialRingsEqPred490 D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.n)) ((U.restrictScalars ℤ).comap ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : CombinatoricsGraphNs978 D.n m ℤ, ∀ x, φ *ᵥ x = (b.equivFun.symm x).1 := ⟨Matrix.of fun i j => (b j).1 i, fun x =>
    funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have inj : Function.Injective φ.mulVec := fun x y e => b.equivFun.symm.injective (Subtype.ext (by rw [← hφ, e, hφ]))
  have la : ∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hφ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [e, hφ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la (ad D.L ℤ (φ *ᵥ Pi.single i 1) *ᵥ φ *ᵥ Pi.single j 1)).1
    ((congrArg (· ∈ U) (ArtinGaloisNs2422.matrix_linear_eq_lem_8840 D.L (Int.castRingHom ℚ) _ _)).mp (h _ ((la _).2 ⟨_, rfl⟩) _ ((la _).2 ⟨_, rfl⟩)))
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin m → CoreArithmeticNs1920 m ℤ, (∀ i k j, c i k j = w i j k) ∧
      ∀ i, φ * c i = ad D.L ℤ (φ *ᵥ Pi.single i 1) * φ := ⟨fun i => Matrix.of fun k j => w i j k, fun _ _ _ => rfl,
    fun i => Matrix.ext fun p j => (congrFun (hw i j) p).symm.trans (by rw [mulVec_mulVec, mulVec_single_one]; rfl)⟩
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 m ℤ, φ * ∑ i, x i • c i = ad D.L ℤ (φ *ᵥ x) * φ := fun x => by
    rw [congrArg φ.mulVec (pi_eq_sum_univ' x)]
    simp only [matrix_linear_eq_lem_13338, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  refine ⟨m, ⟨c, fun i j k => ?_, fun i j => matrix_linear_eq_of_inj_lem_58 inj ?_⟩, φ, inj, matrix_linear_le_lem_2338, la⟩
  · rw [c1, c1]
    exact congrFun (inj (show φ *ᵥ w i j = φ *ᵥ -w j i by rw [mulVec_neg, ← hw, ← hw, matrix_eq_lem_1910])) k
  · simp only [c1]
    rw [matrix_linear_le_lem_2338, ← hw, matrix_linear_eq_lem_4996, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc,
      Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]

theorem poly_exists_lem_24 {Q A B : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := matrix_exists_lem_154 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

theorem matrix_linear_eq_zero_of_inj_lem_4 {φ : CombinatoricsGraphNs978 n m ℤ} (h : Function.Injective φ.mulVec) : LinearMap.ker (matrixMatrixDef_106 φ).mulVecLin = ⊥ :=
  le_bot_iff.1 fun x (e : matrixMatrixDef_106 φ *ᵥ x = 0) => by
    obtain ⟨d, A, -, d0, a, -⟩ := core_arithmetic_exists_lem_586 x x
    obtain rfl : A = 0 := h (matrix_inj_eq_lem_4 (by rw [matrix_linear_eq_of_matrix_lem_974, a, mulVec_smul, e, smul_zero, mulVec_zero, mvpoly_poly_iff_lem_62]))
    exact (matrix_linear_eq_of_ideal_lem d0).1 (a.symm.trans (mvpoly_poly_iff_lem_62.trans (smul_zero _).symm))
theorem inj_eq_zero_lem_12 {α : CombinatoricsGraphNs978 n m ℚ} (h : LinearMap.ker α.mulVecLin = ⊥) : Function.Injective (submoduleMatrixMatrixDef_2 α).mulVec :=
  (injective_iff_map_eq_zero (submoduleMatrixMatrixDef_2 α).mulVecLin).2 fun x (e : submoduleMatrixMatrixDef_2 α *ᵥ x = 0) =>
    ArtinGaloisNs2422.submodule_eq_zero_lem_6 (h ▸ (submodule_matrix_iff_lem_6 (U' := ⊥)).2 (e ▸ zero_mem _))
theorem submodule_matrix_iff_lem_26 (φ : CombinatoricsGraphNs978 n m ℤ) : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_linear_eq_lem_5110 {U : MatrixLinearNs1520 n} {φ : CombinatoricsGraphNs978 n m ℤ} (h : ∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) : U = Submodule.map (matrixMatrixDef_106 φ).mulVecLin ⊤ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨d, A, -, d0, a, -⟩ := core_arithmetic_exists_lem_586 x x
    obtain ⟨B, rfl⟩ := (h A).1 (a ▸ U.smul_mem _ hx)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← a, matrix_linear_eq_of_matrix_lem_974]
    exact ⟨_, trivial, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨d, A, -, d0, a, -⟩ := core_arithmetic_exists_lem_586 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← map_smul, ← a, mulVecLin_apply, ← matrix_linear_eq_of_matrix_lem_974]
    exact (h _).2 ⟨A, rfl⟩

theorem matrix_linear_eq_zero_lem_512 (sp : IsMvpolyPolyExistsPred266) {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y x : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs1668 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) (a : x ∈ matrixLinearDef_666 U)
    (b : x ∈ matrixLinearDef_666 (D.cen U)) : x = 0 := by_contra fun ne => by
  have p := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h.1).dotProduct_mulVec_pos ne
  rw [star_trivial, WittSubspaceNs26.matrix_linear_mem_lem_2632, matrix_linear_eq_lem_2948, show _ ⬝ᵥ _ = _ from ((sp D).2 y h.1).2.2 U d _ (WittSubspaceNs26.submodule_mem_lem_222 h a) x b, neg_zero] at p
  exact p.false

theorem artin_galois_eq_lem_9060 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (sp : IsMvpolyPolyExistsPred266) {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : D.ArtinGaloisNs1668 U y) (d : D.deriv_sum_eq_of_coeff_lem U = U) :
    ∃ (D₁ : PolynomialRingsNs280) (φ : CombinatoricsGraphNs978 D.n D₁.n ℤ), Function.Injective φ.mulVec ∧ (∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧
      (∀ x, submoduleDef_248 x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0 := by
  obtain ⟨m, L, φ, inj, hom, la⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem h.2.1
  have ir := inj_eq_zero_lem_12 (matrix_linear_eq_zero_of_inj_lem_4 inj)
  have finrank_exists_lem_34 : ∀ x, x ∈ matrixLinearDef_666 U ↔ ∃ z, submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 φ) *ᵥ z = x := fun x => by
    rw [matrix_linear_eq_lem_5110 la, submodule_mem_lem_98]
    exact exists_congr fun z => and_iff_right matrix_linear_mem_lem_2534
  have hr := matrix_linear_eq_lem_1280 hom ℝ
  rw [submodule_matrix_iff_lem_26] at ir finrank_exists_lem_34
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U y h).2.2.1
  obtain ⟨y₁, rfl⟩ := (finrank_exists_lem_34 a).1 a1
  have z : ad D.L ℝ (y - φ.map Int.cast *ᵥ y₁) * φ.map (Int.cast : ℤ → ℝ) = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, matrix_eq_lem_1910, matrix_linear_iff_lem_1038.1 a2 _ ((finrank_exists_lem_34 _).2 ⟨v, rfl⟩), neg_zero, zero_mulVec]
  refine ⟨⟨m, L, y₁, ?_⟩, φ, inj, hom, la, z⟩
  generalize φ.map (Int.cast : ℤ → ℝ) = Φ at *
  have e : Φ * ad L ℝ y₁ = ad D.L ℝ y * Φ := by rwa [matrix_linear_eq_lem_7996, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have e' : ∀ A : CoreArithmeticNs1920 m ℝ, Φ * (ad L ℝ y₁ * A) = ad D.L ℝ y * (Φ * A) := fun A => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have matrix_linear_eq_lem_2250 := (WittSubspaceNs26.matrix_mem_lem_114 h.1).1
  have measurableDef_2 : Φ * matrixDef_210 L y₁ = matrixDef_210 D.L y * Φ := by
    rw [matrixDef_210, matrixDef_210, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', e, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨matrix_linear_eq_of_inj_lem_58 ir (by rw [pow_three, e', e', Matrix.mul_neg, e, ← Matrix.neg_mul, ← matrix_linear_eq_lem_2250, pow_three, Matrix.mul_assoc,
    Matrix.mul_assoc]), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, matrix_eq_zero_lem_248, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, matrix_linear_eq_lem_290, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, matrix_linear_eq_lem_12614, neg_pos]
    refine poly_exists_lem_24 ((WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 h.1).conjTranspose_mul_mul_same ir) ?_ fun e0 => x0 (ir ((matrix_linear_eq_zero_lem_512 sp h d ((finrank_exists_lem_34 _).2 ⟨x, rfl⟩)
      (matrix_linear_iff_lem_1038.2 fun w hw => ?_)).trans (mulVec_zero _).symm))
    · have t := matrix_linear_eq_lem_8440 matrix_linear_eq_lem_2250 (matrixDef_210 D.L y *ᵥ Φ *ᵥ x)
      rw [mulVec_mulVec _ (matrixDef_210 D.L y) (matrixDef_210 D.L y), matrix_linear_eq_lem_4560 matrix_linear_eq_lem_2250, one_mulVec] at t
      change _ = -(_ * ad L ℝ (matrixDef_210 L y₁ *ᵥ x))
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ Φ, hr, mulVec_mulVec, measurableDef_2, ← mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hr, transpose_mul, show D.exp_norm_exists_lem_6 y = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, Matrix.mul_assoc Φᵀ (-_), neg_mul, mul_assoc (matrix_linear_mem_lem_2370 D.L ℝ), t, mul_neg,
        ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, mul_assoc (matrix_linear_mem_lem_2370 D.L ℝ), Matrix.mul_neg Φᵀ (-_), Matrix.neg_mul]
    · obtain ⟨v, rfl⟩ := (finrank_exists_lem_34 w).1 hw
      rw [matrix_eq_lem_1910, mulVec_mulVec, ← hr, e0, Matrix.mul_zero, zero_mulVec, neg_zero]

end PureShimura.Top.MatrixLinearNs2288
