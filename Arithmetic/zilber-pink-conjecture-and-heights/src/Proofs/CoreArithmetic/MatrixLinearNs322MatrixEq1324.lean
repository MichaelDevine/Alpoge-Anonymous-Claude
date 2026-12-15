import Proofs.ArtinGalois.PolynomialRingsNs606NormNeZero
import Proofs.MatrixLinear.MatrixLinearNs1450PolynomialRings2
import Proofs.PolynomialRings.MatrixLinearNs1156MatrixLinearExists
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.PolynomialRings.EMvpolyPolyLin

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs322
open Matrix PureShimura.L
open ArtinGaloisNs2080.E (PolynomialRingsNs1770)
open PolynomialRingsNs1684 (matrixMatrixDef_106)

theorem matrix_eq_lem_1324 {n : ℕ} (A B : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem separable_eq_lem_16 {n N : ℕ} {A : CoreArithmeticNs1920 n ℤ} {δ : CoreArithmeticNs1920 n ℚ} (h : matrixMatrixDef_106 A = (N : ℚ) • δ) : MatrixLinearNs2372.matrixMatrixDef_80 A = (N : ℝ) • submoduleMatrixMatrixDef_2 δ := Matrix.ext fun i j => by
  have : (A i j : ℚ) = N * δ i j := congrFun₂ h i j
  change (A i j : ℝ) = N * (δ i j : ℝ)
  exact_mod_cast this
theorem zmodZmodDef (bs : MatrixLinearNs806.IsAbsExistsPred92) (D : PolynomialRingsNs280) (P : matrixLinearDef_768 D.n) {c : ℝ} (c0 : 0 < c) : ∃ b : ℕ, ∀ x (δ δ' : CoreArithmeticNs1920 D.n ℚ) (N : ℕ) A B, D.PolynomialRingsNs6 P c x →
    x ∈ D.X → D.Hom D δ → δ * δ' = 1 → 0 < N → matrixMatrixDef_106 A = (N : ℚ) • δ → matrixMatrixDef_106 B = (N : ℚ) • δ' → (∀ y ∈ D.X, submoduleMatrixMatrixDef_2 δ *ᵥ y = y ↔ y = x) →
    ∃ t : IsPolynomialRingsEqPred490 D.n ℤ, E.MatrixLinearNs946 D ⊤ t x ∧ |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ (((N + 2) ^ b : ℕ) : ℤ) := by
  obtain ⟨C, hC⟩ := bs D P P c c0
  obtain ⟨c₁, h₁⟩ := MatrixLinearNs806.MatrixLinearNs1450.card_eq_lem_12 D.n
  obtain ⟨c₂, h₂⟩ := abs_le_lem_1252 D
  obtain ⟨b, hb⟩ := (PolynomialRingsNs1770.c (∑ i, ∑ j, (matrix_linear_mem_lem_2370 D.L ℤ i j).natAbs)).mul ((((((((((PolynomialRingsNs1770.c ⌈C⌉₊).mul ((PolynomialRingsNs1770.polynomial_rings_eq_lem_6.mul PolynomialRingsNs1770.polynomial_rings_eq_lem_6).mul (PolynomialRingsNs1770.c (D.n + 1)))).add
    PolynomialRingsNs1770.polynomial_rings_eq_lem_6).add (PolynomialRingsNs1770.c 2)).pow c₁).add (PolynomialRingsNs1770.c (mvpolyPolyTotDegDef_2 D))).add (PolynomialRingsNs1770.c 2)).pow c₂).pow 2))
  refine ⟨b, fun x δ δ' N A B r m h i MatrixLinearNs996 a a' f => ?_⟩
  have i' : submoduleMatrixMatrixDef_2 δ * submoduleMatrixMatrixDef_2 δ' = 1 := by rw [← matrix_eq_lem_2850, i]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have matrix_linear_mem_of_norm_lem_8 : (submoduleMatrixMatrixDef_2 δ)ᵀ * D.exp_norm_exists_lem_6 (submoduleMatrixMatrixDef_2 δ *ᵥ x) = D.exp_norm_exists_lem_6 x * submoduleMatrixMatrixDef_2 δ' := by
    change _ * -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L _) = -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L x) * _
    rw [MatrixLinearNs2814.matrixDef_210 (submodule_abs_mem_lem_16 h) i', mul_neg, neg_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, MatrixLinearNs2814.matrix_linear_mem_lem_2370 (submodule_abs_mem_lem_16 h) i']
  rw [(f x m).2 rfl] at matrix_linear_mem_of_norm_lem_8
  have poly_prop_of_coeff_lem_4 : B * A = (N * N : ℤ) • 1 := Matrix.ext fun p q => Int.cast_injective (α := ℚ) (by
    have := congrFun₂ (matrix_eq_lem_1324 B A) p q
    rw [a, a', smul_mul_smul_comm, mul_eq_one_comm.1 i] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero])
  have IsMvpolyPolyCardExistsPred10 := hC x x A B (N * N * (D.n + 1) : ℕ) r r (by rw [separable_eq_lem_16 a, separable_eq_lem_16 a', transpose_smul, smul_mul_assoc, mul_smul_comm, matrix_linear_mem_of_norm_lem_8])
    (by positivity) (by
      rw [poly_prop_of_coeff_lem_4, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast Nat.mul_le_mul_left _ D.n.le_succ)
  have matrix_linear_le_lem_368 : MatrixLinearNs806.MatrixLinearNs1450.CutOutInWeight (IsArtinGaloisIffPred4 δ) (⌈C⌉₊ * (N * N * (D.n + 1)) + N) := by
    refine ⟨Set.range (A - (N : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) : CoreArithmeticNs1920 D.n ℤ), ?_, fun v => ?_⟩
    · rintro _ ⟨p, rfl⟩ q
      have l : |A p q| ≤ (⌈C⌉₊ * (N * N * (D.n + 1)) : ℕ) := by
        exact_mod_cast (IsMvpolyPolyCardExistsPred10 p q).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
      rw [Matrix.sub_apply, Nat.cast_add]
      refine (abs_sub _ _).trans (add_le_add l ?_)
      rw [Matrix.smul_apply, one_apply]
      split_ifs <;> simp
    · rw [matrix_iff_lem_94, ← sub_eq_zero, funext_iff]
      refine (forall_congr' fun p => ?_).trans Set.forall_mem_range.symm
      have : submoduleDef_248 ((A - (N : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) : CoreArithmeticNs1920 D.n ℤ) p) = (N : ℚ) • (δ - 1 : CoreArithmeticNs1920 D.n ℚ) p := funext fun q => by
        have : (A p q : ℚ) = N * δ p q := congrFun₂ a p q
        simp only [submoduleDef_248, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, one_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, this,
          Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub]
      rw [this, dotProduct_smul, smul_eq_zero_iff_right (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'), dotProduct_comm]
      exact Eq.congr_left (congrFun (show δ *ᵥ v - v = (δ - 1) *ᵥ v by rw [sub_mulVec, one_mulVec]) p)
  obtain ⟨t, p, s⟩ := h₂ x δ _ h m f (h₁ _ _ matrix_linear_le_lem_368)
  refine ⟨t, p, le_trans ?_ (Int.ofNat_le.2 (hb N))⟩
  beta_reduce
  rw [Nat.cast_mul, Nat.cast_pow _ 2, Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  generalize (_ + _ + 2 : ℤ) ^ c₂ = Y at s ⊢
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Nat.cast_sum, Int.natCast_natAbs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_left_comm, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (s i) (s j) (abs_nonneg _) ((abs_nonneg _).trans (s i))) (abs_nonneg _)
theorem core_arithmetic_eq_lem_13896 (re : IsArtinGaloisExistsPred504) (bs : MatrixLinearNs806.IsAbsExistsPred92) : IsAbsIffPred20 := fun D _ => by
  obtain ⟨c, PP, c0, matrix_linear_exists_lem_470⟩ := re D
  choose b hb using fun P => zmodZmodDef bs D P c0
  refine ⟨∑ P ∈ PP, b P, fun x δ N h ⟨MatrixLinearNs996, d, A, B, a, a'⟩ m f => ?_⟩
  obtain ⟨γ, g, P, hP, r⟩ := matrix_linear_exists_lem_470 x m
  have u := MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 g
  have u' := MatrixLinearNs806.MatrixLinearNs1156.polynomial_rings_eq_lem_90 (inv_mem g)
  have e : ∀ y, submoduleMatrixMatrixDef_2 (submoduleDef_162 γ * δ * submoduleDef_162 γ⁻¹) *ᵥ y = arithmeticAction γ (submoduleMatrixMatrixDef_2 δ *ᵥ arithmeticAction γ⁻¹ y) := fun y => by
    rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_mulVec, congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ), congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ⁻¹)]
  have k : ∀ y, arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := fun y => by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have k' : ∀ y, arithmeticAction γ (arithmeticAction γ⁻¹ y) = y := fun y => by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, mul_inv_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]
  have z : ∀ {A ε}, matrixMatrixDef_106 A = (N : ℚ) • ε → matrixMatrixDef_106 (γ.1 * A * γ⁻¹.1) = (N : ℚ) • (submoduleDef_162 γ * ε * submoduleDef_162 γ⁻¹) := fun q => by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, q, mul_smul_comm, smul_mul_assoc]; rfl
  have i : submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 ∧ submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 := matrix_linear_eq_lem_8980 γ
  obtain ⟨t, p, s⟩ := hb P _ (submoduleDef_162 γ * δ * submoduleDef_162 γ⁻¹) (submoduleDef_162 γ * δ⁻¹ * submoduleDef_162 γ⁻¹) N _ _ r (u.2.le ⟨x, m, rfl⟩) ⟨MatrixLinearNs2814.mul (MatrixLinearNs2814.mul (matrix_linear_eq_lem_11240 u) h.1) (matrix_linear_eq_lem_11240 u'), fun y w =>
    (congrArg (· ∈ D.X) (e y)).mpr (u.2.le ⟨_, h.2 _ (u'.2.le ⟨y, w, rfl⟩), rfl⟩)⟩ (by
      rw [mul_assoc, ← mul_assoc (submoduleDef_162 γ⁻¹), ← mul_assoc (submoduleDef_162 γ⁻¹), i.2, one_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, i.1])
    MatrixLinearNs996 (z a) (z a') fun y w => by
      rw [e]
      exact ⟨fun q => (k' y).symm.trans (congrArg _ ((f _ (u'.2.le ⟨y, w, rfl⟩)).1 ((k _).symm.trans (congrArg _ q)))),
        fun q => by rw [q, k]; exact congrArg _ ((f x m).2 rfl)⟩
  refine ⟨γ⁻¹.1 *ᵥ t, ⟨trivial, fun v _ q => ?_⟩, le_of_eq_of_le (congrArg _ ?_) (s.trans (Int.ofNat_le.2
    (Nat.pow_le_pow_right (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hP))))⟩
  · have := MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (R := ℚ) u) v (submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_248 t)
    rw [mulVec_mulVec _ (artinGaloisDef_1108 ℚ γ) (submoduleDef_162 γ⁻¹), show artinGaloisDef_1108 ℚ γ * submoduleDef_162 γ⁻¹ = 1 from i.1, one_mulVec, show submoduleDef_162 γ⁻¹ *ᵥ submoduleDef_248 t = _ from (WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974 _ t).symm,
      q, mulVec_zero] at this
    have w := p.2 _ trivial this.symm
    rw [← matrix_eq_lem_1592, show submoduleMatrixMatrixDef_2 (artinGaloisDef_1108 ℚ γ) *ᵥ matrix_linear_prop_of_prime_lem_26 v = _ from congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) _] at w
    exact (k _).symm.trans ((congrArg _ ((MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (R := ℝ) u) x (matrix_linear_prop_of_prime_lem_26 v)).trans w)).trans (mulVec_zero _))
  · conv_rhs => rw [← MatrixLinearNs2814.matrix_linear_mem_lem_2370 u'.1 γ.inv_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end PureShimura.PolynomialRingsNs606.MatrixLinearNs322
