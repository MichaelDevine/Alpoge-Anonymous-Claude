import Proofs.MatrixLinear.MatrixLinearNs310ArtinGaloisStruct252
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1308
import Proofs.MatrixLinear.MatrixLinearNs1124MatrixLinearIff
import Proofs.AbelianHeights.NMatrixAbsExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W
open Matrix
open MatrixLinearNs2372.N (zmodZmodDef)

def MatrixLinearNs2044 (c : ℝ) (n : ℕ) : Prop := 0 < c ∧ ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
  ∃ (P : GL (Fin n) ℤ) (χ : Fin n → ℝ), MatrixLinearNs2372.ConvexMeasureNs1494 c ((MatrixLinearNs2372.matrixMatrixDef_80 P.1)ᵀ * Q * MatrixLinearNs2372.matrixMatrixDef_80 P.1) χ
open MatrixLinearNs2372 PureShimura.R in
theorem matrix_linear_eq_lem_9892 (sqrtNormIntegralDef : ArtinGaloisNs94) {n : ℕ} {c : ℝ} (hc : 0 < c) (H : ∀ τ ∈ absDef_314 n, ∃ γ : IsMultiplicativeSpectrumPoint n, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) : MatrixLinearNs2044 c n := by
  refine ⟨hc, fun Q hQ => ?_⟩
  obtain ⟨l, hl, L⟩ := CoreArithmeticNs4000.sum_le_of_matrix_lem_58 hQ
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 < t ∧ c ^ 2 * (t * l) = 2 := ⟨2 / (c ^ 2 * l), by positivity, by field_simp⟩
  have mvpolyPolyIdealDef_116 := hQ.smul ht
  have im : (Complex.I • (t • Q).map Complex.ofReal).map Complex.im = t • Q := by ext; simp
  have re : (Complex.I • (t • Q).map Complex.ofReal).map Complex.re = 0 := by ext; simp
  have hτ : Complex.I • (t • Q).map Complex.ofReal ∈ absDef_314 n :=
    ⟨((show (t • Q).IsSymm from mvpolyPolyIdealDef_116.1).map _).smul _, im.symm ▸ mvpolyPolyIdealDef_116⟩
  obtain ⟨γ, ⟨IsMatrixSumEqPred2, polynomial_rings_eq_lem_6492⟩, r1, r2, matrix_linear_le_lem_238, -⟩ := H _ hτ
  have x := (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).2
  have sp := SymplecticGroup.mem_iff.1 γ.2
  have sY : ((arithmeticAction γ.1 (Complex.I • (t • Q).map Complex.ofReal)).map Complex.im).IsSymm := polynomial_rings_eq_lem_6492.1
  generalize arithmeticAction γ.1 _ = τ at *
  rw [← fromBlocks_toBlocks γ.1] at x sp
  generalize γ.1.toBlocks₁₁ = A, γ.1.toBlocks₁₂ = B, γ.1.toBlocks₂₁ = C, γ.1.toBlocks₂₂ = D at x sp
  rw [show CoreArithmeticNs4000.artin_galois_iff_lem_86 (fromBlocks A B C D) = fromBlocks (matrixMatrixDef_80 A) (matrixMatrixDef_80 B) (matrixMatrixDef_80 C) (matrixMatrixDef_80 D) from fromBlocks_map _ _ _ _ _,
    artinGaloisDef_132, artinGaloisDef_132, im, re] at x
  simp only [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero] at x sp
  change ∀ i, c ≤ (τ.map Complex.im) i i at r1
  change ∀ i j, c * |(τ.map Complex.im) i j| ≤ (τ.map Complex.im) i i at r2
  change ∀ m : Fin n → ℝ, c * ∑ i, (τ.map Complex.im) i i * m i ^ 2 ≤ _ at matrix_linear_le_lem_238
  generalize τ.map Complex.im = Y, τ.map Complex.re = X at *
  have h_step_hyp_18576 := polynomial_rings_eq_lem_6492.det_pos.ne'.isUnit
  have s1 : matrixMatrixDef_80 B * (matrixMatrixDef_80 C)ᵀ + -(matrixMatrixDef_80 A * (matrixMatrixDef_80 D)ᵀ) = -1 := by
    have := congrArg CoreArithmeticNs4000.artin_galois_iff_lem_86 sp.2.1
    simp only [map_add, map_neg, map_mul, map_one] at this; exact this
  have s2 : matrixMatrixDef_80 D * (matrixMatrixDef_80 C)ᵀ + -(matrixMatrixDef_80 C * (matrixMatrixDef_80 D)ᵀ) = 0 := by
    have := congrArg CoreArithmeticNs4000.artin_galois_iff_lem_86 sp.2.2.2
    simp only [map_add, map_neg, map_mul, map_zero] at this; exact this
  have S : matrixMatrixDef_80 D * (t • Q)⁻¹ * (matrixMatrixDef_80 D)ᵀ + matrixMatrixDef_80 C * (t • Q) * (matrixMatrixDef_80 C)ᵀ = Y⁻¹ := by
    linear_combination (norm := noncomm_ring) x.2.2.1 * (matrixMatrixDef_80 D)ᵀ - x.2.2.2 * (matrixMatrixDef_80 C)ᵀ - Y⁻¹ * s1 + Y⁻¹ * X * s2
  obtain rfl : C = 0 := by
    ext i j
    by_contra h0
    have a1 : (1 : ℝ) ≤ matrixMatrixDef_80 C i j ^ 2 := by
      simpa [matrixMatrixDef_80] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    have a2 := (mul_le_mul_of_nonneg_left (a1.trans (Finset.single_le_sum (f := fun j => matrixMatrixDef_80 C i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))) hl.le).trans (L (matrixMatrixDef_80 C i))
    have a3 : 0 ≤ (matrixMatrixDef_80 D * (t • Q)⁻¹ * (matrixMatrixDef_80 D)ᵀ) i i := (mvpolyPolyIdealDef_116.inv.posSemidef.mul_mul_conjTranspose_same _).diag_nonneg
    have polynomial_rings_le_lem_1128 : (matrixMatrixDef_80 C * (t • Q) * (matrixMatrixDef_80 C)ᵀ) i i = t * (matrixMatrixDef_80 C i ⬝ᵥ Q *ᵥ matrixMatrixDef_80 C i) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]; rfl
    have polynomial_rings_le_lem_1056 := congrFun (congrFun S i) i
    have polynomial_rings_exists_lem_148 := matrix_linear_le_lem_238 (Y⁻¹ *ᵥ Pi.single i 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ h_step_hyp_18576, one_mulVec, dotProduct_single, mul_one, mulVec_single_one] at polynomial_rings_exists_lem_148
    have a7 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => Y k k * Y⁻¹.col i k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (r1 k)) (sq_nonneg _)) (Finset.mem_univ i)) hc.le).trans polynomial_rings_exists_lem_148
    rw [Matrix.add_apply, polynomial_rings_le_lem_1128] at polynomial_rings_le_lem_1056
    have core_arithmetic_le_lem_6554 : t * l ≤ Y⁻¹ i i := by nlinarith
    have artin_galois_le_lem_2288 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (r1 i) (sq_nonneg (Y⁻¹ i i))) hc.le
    change c * (Y i i * Y⁻¹ i i ^ 2) ≤ Y⁻¹ i i at a7
    have := mul_pos ht hl
    nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_6554 (mul_nonneg (sq_nonneg c) (this.le.trans core_arithmetic_le_lem_6554))]
  have z : matrixMatrixDef_80 (0 : Matrix (Fin n) (Fin n) ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have core_arithmetic_le_lem_4728 : D * Aᵀ = 1 := by simpa using sp.2.2.1
  have core_arithmetic_le_lem_2850 : matrixMatrixDef_80 D * (matrixMatrixDef_80 A)ᵀ = 1 := (matrix_det_abs_exists_lem D Aᵀ).symm.trans (core_arithmetic_le_lem_4728 ▸ map_one CoreArithmeticNs4000.artin_galois_iff_lem_86)
  have y : matrixMatrixDef_80 A * Q * (matrixMatrixDef_80 A)ᵀ = t⁻¹ • Y := by
    have := x.2.2.1
    rw [z, Matrix.mul_zero, neg_zero, add_zero] at this
    rw [eq_inv_smul_iff₀ ht.ne', ← Matrix.smul_mul, ← Matrix.mul_smul]
    nth_rewrite 1 [← mul_nonsing_inv_cancel_left _ (matrixMatrixDef_80 A) h_step_hyp_18576]
    rw [← this, mul_assoc Y, nonsing_inv_mul_cancel_right _ _ mvpolyPolyIdealDef_116.det_pos.ne'.isUnit, mul_assoc, core_arithmetic_le_lem_2850, mul_one]
  have convexMeasureDef_126 := inv_pos.2 ht
  refine ⟨⟨Aᵀ, D, mul_eq_one_comm.1 core_arithmetic_le_lem_4728, core_arithmetic_le_lem_4728⟩, fun i => t⁻¹ * Y i i, (show _ = _ from y).symm ▸
    ⟨sY.smul _, fun i => mul_pos convexMeasureDef_126 (hc.trans_le (r1 i)), fun i j => ?_, fun m => ?_⟩⟩
  · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos convexMeasureDef_126, mul_left_comm]; exact mul_le_mul_of_nonneg_left (r2 i j) convexMeasureDef_126.le
  · simp only [mul_assoc, ← Finset.mul_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (matrix_linear_le_lem_238 m) convexMeasureDef_126.le
theorem core_arithmetic_exists_lem_600 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (n : ℕ) : MatrixLinearNs2044 (1 / zmodZmodDef n) n := matrix_linear_eq_lem_9892 sqrtNormIntegralDef
  (one_div_pos.2 (Nat.cast_pos.2 (by unfold zmodZmodDef; positivity))) fun τ m => ((matrix_linear_exists_lem_470 n).1 τ m).imp fun _ => (matrix_linear_exists_lem_470 n).2 _
open PureShimura PureShimura.CoreArithmeticNs3740 in
theorem matrix_linear_eq_lem_4014 {n : ℕ} {c₀ : ℝ} (h : MatrixLinearNs2044 c₀ n) : MatrixLinearNs310.MatrixLinearNs1858 (((n + 1) * (c₀⁻¹ + 1)) ^ (2 * n + 1)) n := by
  obtain ⟨hc₀, hW⟩ := h
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := ((n : ℝ) + 1) * (c₀⁻¹ + 1) with ha
  have h_lt_hyp_464 : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by rw [ha]; nlinarith
  have hac : c₀⁻¹ ≤ a := by rw [ha]; nlinarith
  have matrix_linear_eq_lem_2406 : ∀ j ≤ n, (j : ℝ) / c₀ ≤ a := fun j hj => by
    have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
    rw [div_eq_mul_inv, ha]
    nlinarith
  have polynomial_rings_eq_lem_5864 : ∀ j ≤ n, (j : ℝ) / c₀ * c₀⁻¹ ≤ a ^ 2 := fun j hj => by
    calc (j : ℝ) / c₀ * c₀⁻¹ ≤ a * a := mul_le_mul (matrix_linear_eq_lem_2406 j hj) hac (by positivity) (by linarith)
      _ = a ^ 2 := by ring
  set c : ℝ := a ^ (2 * n + 1) with hc
  have h_mem_hyp_1458 : ∀ k, k ≤ 2 * n + 1 → a ^ k ≤ c := fun k hk => pow_le_pow_right₀ polynomial_rings_lt_lem_106 hk
  have hc1 : 1 ≤ c := one_le_pow₀ polynomial_rings_lt_lem_106
  have H1 : ∀ j ≤ n, c₀⁻¹ ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ h_lt_hyp_464.le hac j).trans (h_mem_hyp_1458 j (by omega))
  have H2 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c := fun j hj =>
    (pow_le_pow_left₀ (by positivity) (matrix_linear_eq_lem_2406 j hj) j).trans (h_mem_hyp_1458 j (by omega))
  have MatrixLinearNs1458 : ∀ j ≤ n, ((j : ℝ) / c₀) ^ j ≤ c₀ ^ j * c := fun j hj => by
    have h1 : ((j : ℝ) / c₀) ^ j = c₀ ^ j * ((j : ℝ) / c₀ * c₀⁻¹) ^ j := by
      rw [mul_pow, ← mul_assoc, mul_comm (c₀ ^ j), mul_assoc, ← mul_pow c₀ c₀⁻¹, mul_inv_cancel₀ hc₀.ne',
        one_pow, mul_one]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((j : ℝ) / c₀ * c₀⁻¹) ^ j ≤ (a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (polynomial_rings_eq_lem_5864 j hj) j
      _ = a ^ (2 * j) := by rw [← pow_mul]
      _ ≤ c := h_mem_hyp_1458 _ (by omega)
  have hci : c⁻¹ ≤ c₀ := by
    rw [inv_le_comm₀ (by linarith) hc₀]
    exact hac.trans (by simpa using h_mem_hyp_1458 1 (by omega))
  refine ⟨hc1, fun Q hQ => ?_⟩
  obtain ⟨P0, prop_fld_28, h_prod_ne_zero_hyp_6⟩ := hW Q hQ
  obtain ⟨P, χ, hmono, h_prod_eq_hyp_8⟩ := mono_exists_lem_2 Q P0 prop_fld_28 h_prod_ne_zero_hyp_6
  exact ⟨P, χ, hmono, matrix_linear_prop_lem_1210 (inv_nonneg.2 (by linarith)) hci h_prod_eq_hyp_8,
    prod_le_of_mono_lem hc₀ hc1 H1 H2 MatrixLinearNs1458 Q hQ P χ hmono h_prod_eq_hyp_8⟩
def matrixDef_390 (n : ℕ) : ℕ := ((n + 1) * (zmodZmodDef n + 1)) ^ (2 * n + 1)
theorem coreArithmeticDef_2634 (tac_step_4 : MatrixLinearNs2372.N.IsAbelianHeightsExistsPred208) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (n : ℕ) : MatrixLinearNs310.MatrixLinearNs1858 (matrixDef_390 n) n := by
  have := matrix_linear_eq_lem_4014 (core_arithmetic_exists_lem_600 tac_step_4 sqrtNormIntegralDef n)
  rw [one_div, inv_inv] at this
  exact_mod_cast this
end PureShimuraBounds.W
namespace PureShimura.MatrixLinearNs1124
open Matrix Module NumberField PureShimura.L PureShimura.E.MatrixLinearNs1048
open W (IsPolynomialRingsNeZeroPred IsMvpolyPolyExistsPred54)
theorem _root_.PureShimuraBounds.W.matrix_linear_iff_lem_946 (n : ℕ) (D : PolynomialRingsNs280) (X : ℕ) (hn : D.n ≤ n) (s : IsPolynomialRingsNeZeroPred D) (hX : |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X) :
    PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs942 ((1 + (2 * (n * n) + 2) * (n * n)) * 2) D X := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (coeff_eq_lem_6 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (matrix_linear_eq_lem_2360 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := matrix_det_eq_lem_316 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : IsMvpolyPolyExistsPred54 D = coeff_eq_lem_6 D.L ℚ := Set.ext fun _ => mvpoly_poly_eq_lem_914.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* CoreArithmeticNs1920 D.n ℚ), ∀ ω, ω ∈ coeff_eq_lem_6 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨coeff_eq_lem_6 D.L ℚ, f.toField, (coeff_eq_lem_6 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ coeff_eq_lem_6 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : CoreArithmeticNs1920 D.n ℤ →+* CoreArithmeticNs1920 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have matrix_le_lem_204 : z (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun q => det_ne_zero_lem_14 (R := ℚ) D.mem (by rw [← matrix_le_lem_204, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((matrix_linear_mem_lem_2370 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (matrix_linear_mem_lem_2370 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := linear_recurrence_exists_of_matrix_lem_6 ρ (core_arithmetic_eq_of_matrix_lem_184 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mvpoly_poly_eq_lem_914.1 (m x), mul_assoc, mvpoly_poly_eq_lem_914.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mvpoly_poly_eq_lem_914.1 (m ξ), mul_assoc, ← submodule_matrix_mem_lem_6 (m ξ), ← matrix_linear_eq_lem_12614, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (matrix_linear_mem_lem_2370 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have val_iff_lem_160 := Int.natAbs_le_of_dvd_ne_zero (discr_finrank_dvd_lem_2 _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ core_arithmetic_eq_of_matrix_lem_184 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at val_iff_lem_160
  obtain ⟨b, hb⟩ := CoreArithmeticNs2568.PolynomialRingsNs402.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (coeff_eq_lem_6 D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ coeff_eq_lem_6 D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (PolynomialRingsNs1684.matrixMatrixDef_106 '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((matrix_linear_mem_lem_2370 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ coeff_eq_lem_6 D.L ℝ := r ▸ matrix_linear_mem_lem_1180 (m _)
  obtain ⟨P, P', d, u, q, w⟩ := matrix_exists_lem_154 (Q := D.exp_norm_exists_lem_6 y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * T := mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_mem_lem_1862 c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mvpoly_poly_eq_lem_914.1 c y) 2).smul_right (2 : ℝ))
    rw [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [CoreArithmeticNs3740.euclid_norm_eq_lem_8, CoreArithmeticNs3740.euclid_norm_eq_lem_8, q, w, pow_mul]
  refine core_arithmetic_eq_lem_5852 u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := linear_recurrence_eq_of_matrix_lem_22 ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast combinatorics_graph_le_lem_30 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) val_iff_lem_160)
end PureShimura.MatrixLinearNs1124
