import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart4
import Proofs.MatrixLinear.ComplexAnalyticNs108LinIndepSubmodule
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExistsPart2
import Proofs.PolynomialRings.ComplexAnalyticNs108DiffExists
import Proofs.PolynomialRings.ComplexAnalyticNs108MvpolyPolyIdeal
import Proofs.CoreArithmetic.CoreArithmeticNs2394CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2394CoreArithmeticNs1426
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsExists
import Proofs.MatrixLinear.CoreArithmeticNs2394Poly92
import Proofs.CombinatoricsGraph.CoreArithmeticNs2394ExpLe462
import Proofs.CoreArithmetic.GCoreArithmeticEq
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart6
set_option autoImplicit false
noncomputable section
section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def IsPolyNormAbsExistsPred : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    polynomialRingsDef_288 a = polynomialRingsDef_288 a * (r₀ • 1 + r₁ • b) * polynomialRingsDef_288 b
open Polynomial in
theorem matrix_linear_eq_lem_13188 : IsPolyNormAbsExistsPred := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have matrix_linear_eq_lem_9940 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have matrix_linear_eq_lem_662 := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at matrix_linear_eq_lem_9940
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at matrix_linear_eq_lem_662
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 matrix_linear_eq_lem_662
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  rw [hq] at e2 matrix_linear_eq_lem_9940
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) matrix_linear_eq_lem_9940
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 matrix_linear_eq_lem_662
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : polynomialRingsDef_288 a * u = 0 := by rw [polynomialRingsDef_288, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => polynomialRingsDef_288 a * z) matrix_linear_eq_lem_662
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (polynomialRingsDef_288 a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem matrix_linear_eq_lem_4142 : coefficientNorm → IsPolynomialRingsExistsPred302 → IsMatrixLinearEqPred1402 → IsPolyNormAbsExistsPred → IsDiffExistsPred := by
  intro l1 matrix_linear_le_lem_506 _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := matrix_linear_le_lem_506 g R₀ hR hg₀
  set m : ℝ := (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 hg₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 1) b₀)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126 (j := j) (R := CoreArithmeticNs1418.E 1 R₀) (b₁)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126 (j := j) (R := CoreArithmeticNs1418.E 1 R₀) (b₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun y => ⟨fun w => polynomialRingsDef_288 (complexAnalyticDef_62 (MatrixLinearNs476 (sym w)) (MatrixLinearNs476 (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : CoreArithmeticNs2824 fun _ : complexAnalyticDef_90 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.matrix_linear_eq_lem_192 (4 * I)).matrix_linear_eq_lem_192 (2 * I)
    exact fun p q => (core_arithmetic_eq_lem_14406.mul h1 p q).sub (h1.mul core_arithmetic_eq_lem_14406 p q)
  change (complexAnalyticDef_62 (artinGaloisDef_132 (sym w)) (artinGaloisDef_132 (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → AbelianHeightsNs314 B (artinGaloisDef_132 (sym w)) →
    _ ∧ (_ → AbelianHeightsNs314 _ ((complexAnalyticDef_62 (artinGaloisDef_132 (sym w)) (artinGaloisDef_132 (sym w)) ^ 2) y))
  have hτ : sym w ∈ absDef_314 g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (artinGaloisDef_132 τ) * toC (artinGaloisDef_132 τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := core_arithmetic_eq_lem_16906 (MatrixLinearNs476 τ) (toC (artinGaloisDef_132 τ))
  rw [core_arithmetic_eq_lem_4564 l1 hτ, matrix_eq_lem_120, core_arithmetic_eq_zero_lem_842] at hb
  have hr := core_arithmetic_eq_lem_7432 (artinGaloisDef_132 τ)
  have matrix_linear_le_lem_2040 : ∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 τ) → CoreArithmeticNs1426 (4 * m * B) (complexAnalyticDef_62 (toC (artinGaloisDef_132 τ)) (toC (artinGaloisDef_132 τ))) := fun B h => card_eq_lem_638 (core_arithmetic_iff_of_matrix_lem_22.2 h)
  have witt_subspace_eq_lem_336 := core_arithmetic_eq_zero_lem_922 _ hsq
  have core_arithmetic_exists_lem_182 := core_arithmetic_eq_zero_lem_922 _ (matrix_eq_zero_lem_208 τ)
  have polynomial_rings_le_lem_1078 : ∀ B, AbelianHeightsNs314 B (MatrixLinearNs476 τ) → CoreArithmeticNs1426 (4 * m * B) (complexAnalyticDef_62 (MatrixLinearNs476 τ) (MatrixLinearNs476 τ)) := fun B h => card_eq_lem_638 h
  generalize complexAnalyticDef_62 (toC (artinGaloisDef_132 τ)) (toC (artinGaloisDef_132 τ)) = D at *
  generalize complexAnalyticDef_62 (MatrixLinearNs476 τ) (MatrixLinearNs476 τ) = E at *
  generalize complexAnalyticDef_62 (artinGaloisDef_132 τ) (artinGaloisDef_132 τ) = D₀ at *
  have linear_recurrence_eq_lem_486 := ops _ E D witt_subspace_eq_lem_336 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have linear_recurrence_eq_lem_500 := ops _ D E core_arithmetic_exists_lem_182 (by rw [← hb]; noncomm_ring)
  have linear_recurrence_eq_lem_320 : polynomialRingsDef_288 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [polynomialRingsDef_288, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB matrix_eq_zero_lem_168 => ?_⟩
  · have z : (0 : PlacedSiteTensor g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [linear_recurrence_eq_lem_486, Module.End.mul_apply, linear_recurrence_eq_lem_320, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have val_fld_2436 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have h_eq_hyp_1930 := (hE τ hτ).2.1 B (by linarith) matrix_eq_zero_lem_168
  have h_step_hyp_25520 : AbelianHeightsNs314 (2 * (C * B ^ 2)) (MatrixLinearNs476 τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : ArtinGaloisNs1088 g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (matrix_lt_lem_32 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [h_eq_hyp_1930 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have h_step_hyp_49314 : CoreArithmeticNs1426 K E := polynomial_rings_le_lem_1078 _ h_step_hyp_25520
  have h_step_hyp_41280 : CoreArithmeticNs1426 K D := matrix_linear_le_lem_2040 _ (artin_galois_le_lem_50 matrix_eq_zero_lem_168 (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have h_mvpoly_poly_eq_hyp_2 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((core_arithmetic_eq_lem_18116 h_step_hyp_49314).mono (le_trans ?_ hK1)) μ _ (core_arithmetic_iff_of_matrix_lem_22.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right h_mvpoly_poly_eq_hyp_2 (by nlinarith)
  · have core_arithmetic_le_lem_1400 := ((core_arithmetic_eq_lem_18116 h_step_hyp_41280).mul ((card_eq_lem_120.smul r₀).add (h_step_hyp_49314.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h_mvpoly_poly_eq_hyp_2) hK1)
    have h1 := core_arithmetic_le_lem_1400 μ _ hF p q
    rw [← Module.End.mul_apply, ← linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
end

section
set_option linter.deprecated false
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
theorem matrix_linear_exists_lem_812 (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem matrix_linear_eq_lem_3674 : MatrixLinearNs992 → ArtinGaloisNs2432 → IsNormMemPred2 → IsComplexAnalyticExistsPred14 → IsMatrixLinearExistsPred508 → IsExpCardExistsPred6 := by
  intro core_arithmetic_le_lem_6338 val_fld_5530 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 matrix_linear_eq_lem_13066 g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨C0, -, hE⟩ := matrix_linear_le_lem_506 g
  obtain ⟨C, b₀, hC, hT⟩ := matrix_linear_eq_lem_13066 g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (16 * C) 4
  set n := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hn
  obtain ⟨m, e₀, hm⟩ := matrix_linear_exists_lem_812 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_eq_hyp_8532 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 p 1
  obtain ⟨matrix_linear_eq_lem_12938, e₃, h3⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 ((D + 6) ^ c₀) c₀
  refine ⟨c2 + matrix_linear_eq_lem_12938, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hg₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 h_le_hyp_7832)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 2) b₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ h_step_hyp_5020 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := hG.base
  have hY := hG.two
  have hR := mvpoly_poly_eq_lem_1986.1
  have val_fld_588 : 1 ≤ Z := by linarith
  set E := Real.exp Z with h_exp_le_hyp_114
  have h_step_hyp_29334 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have val_fld_2826 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_hyp_5020
  have h_le_hyp_11368 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with matrix_eq_zero_lem_168
  have witt_subspace_eq_lem_336 : 18 * E ≤ q := Nat.le_ceil _
  have ConvexMeasureNs1344 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have ConvexMeasureNs1902 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_hyp_604 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 ConvexMeasureNs1902
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have core_arithmetic_exists_lem_182 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have CoreArithmeticNs820 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_hyp_604, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul core_arithmetic_exists_lem_182 CoreArithmeticNs820 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul polynomial_rings_eq_lem_3516 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_hyp_604, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [polynomial_rings_eq_lem_4406, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : PlacedSiteTensor g ℤ, j < J → AbelianHeightsNs314 (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, IsComplexAnalyticMemPred8 𝔥 (τ false) ∧ MatrixLinearNs80 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + matrix_linear_eq_lem_12938) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.norm_le_lem_740 j (q * J) (mul_pos q0 ConvexMeasureNs1902)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((val_fld_5530 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((core_arithmetic_le_lem_6338 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have polynomial_rings_le_lem_1128 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := matrix_linear_eq_lem_2406 g a mvpoly_poly_eq_lem_1986 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, polynomial_rings_eq_lem_4406, ← core_arithmetic_le_lem_4402] at e1
    have e2 := ((hE _ (hG.lin_indep_exists_lem.mem _ polynomial_rings_exists_lem_690 false)).2.2.2 _ a1.1.1).2
    have matrix_linear_eq_lem_9940 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨artin_galois_le_lem_50 ((hT 𝔥 _ N v hN core_arithmetic_eq_lem_15176).2.2.1 _ (by linarith) matrix_linear_eq_lem_9940) ?_, τ, hτ1, hτ2, 𝔥, N, a1, core_arithmetic_eq_lem_15176, ?_⟩⟩
    · have polynomial_rings_le_lem_1056 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := polynomial_rings_le_lem_1128.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_eq_hyp_8532.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) polynomial_rings_le_lem_1056 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at polynomial_rings_le_lem_1128
      exact (polynomial_rings_le_lem_1128.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ val_fld_588 (by omega))
  choose v core_arithmetic_eq_lem_15176 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : PlacedSiteTensor g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    card_exists_of_norm_lem J v (E ^ p) E (one_le_pow₀ val_fld_2826) (by linarith) (fun j hj => (core_arithmetic_eq_lem_15176 j hj).1) (by
    refine le_trans ?_ ConvexMeasureNs1344
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 ConvexMeasureNs1902).ne')).1 h
  · refine artin_galois_le_lem_50 ((p2 ideal_zmod_eventually_lem hj0).2 ▸ (core_arithmetic_eq_lem_15176 ideal_zmod_eventually_lem (p2 ideal_zmod_eventually_lem hj0).1).1) ?_
    rw [h_exp_le_hyp_114, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (core_arithmetic_eq_lem_15176 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end MatrixLinearNs2372.ComplexAnalyticNs108
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem matrix_linear_eq_lem_5166 : coefficientNorm → ArtinGaloisNs94 → LinIndepSubmoduleCardStruct → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 → IsAbsMemPred32 → IsPolynomialRingsExistsPred228 := by
  intro l1 sqrtNormIntegralDef gram _ artin_galois_le_of_submodule_sum_lem cont_abs_mem_lem_2 g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := artin_galois_le_of_submodule_sum_lem g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((artinGaloisDef_1040 g × artinGaloisDef_1040 g) × (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) (CoreArithmeticNs1418.E 1 R₀) (hR.E 1) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (CoreArithmeticNs1418.Le.card_exists_lem_14 (CoreArithmeticNs1418.Le.coreArithmeticDef_56 hg₀)))
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 hg₀)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₁)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 2) b₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB h_eq_hyp_9522 core_arithmetic_eq_lem_15176 τ hτ matrix_eq_zero_lem_168 h0 hη hw
  obtain ⟨supp_coeff_le_of_mvpoly_poly_lem_80, n, w, hn, h_deriv_hyp_20, hli, mvpoly_poly_submodule_exists_lem_6⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB core_arithmetic_eq_lem_15176 fun a ha => by
    have h := h_eq_hyp_9522 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → PlacedSiteTensor g ℤ := fun γ => complexAnalyticDef_70 (ρ false γ) * v * complexAnalyticDef_70 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, core_arithmetic_eq_lem_13604, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, complexAnalyticDef_70 (ρ false γ) * z * complexAnalyticDef_70 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, core_arithmetic_eq_lem_994, mul_assoc]⟩
  have hW : submoduleDef_294 (Set.range y) = Submodule.span ℝ (Set.range fun i => submoduleDef_244 (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := mvpoly_poly_submodule_exists_lem_6 γ (hA' γ)
      rwa [submoduleDef_294, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (complexAnalyticDef_62 (artinGaloisDef_132 (τ false)) (artinGaloisDef_132 (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleDef_294 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((cont_abs_mem_lem_2 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleDef_294 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [core_arithmetic_eq_zero_lem_842, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have val_fld_2436 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have h_step_hyp_13734 := matrix_linear_prop_of_lin_indep_abs_lem_2 ((hg _ val_fld_2436).1 n) (fun i => y (w i)) (fun i => artin_galois_le_lem_50 (supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at h_step_hyp_13734
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => matrix_linear_eq_lem_2358 _ (core_arithmetic_eq_zero_lem_922 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, AbelianHeightsNs314 ε (polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))))) →
      ∀ i, polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))) = 0 := by
    intro τ' hτ'
    refine matrix_linear_eq_zero_of_submodule_abs_lem _ _ (hq τ' hτ').1 (fun i => ?_) K ε h_step_hyp_13734 ?_
    · rw [← hW, matrix_linear_eq_lem_13254]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have h_le_hyp_8702 := hz τ hτ fun i p q => by
    obtain ⟨L, val_fld_5668, hL2, val_fld_4420⟩ := h_deriv_hyp_20 i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact val_fld_5668.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← val_fld_4420, List.prod_inv_reverse]⟩
    rw [map_inv, (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (F.mem τ hτ false)).2] at h1
    have h_lt_hyp_1032 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 _ _ (h_deriv_hyp_20 i)
    refine le_trans (matrix_linear_prop_of_card_lem_20 _ _ v hm hB matrix_eq_zero_lem_168 (artin_galois_le_lem_50 mvpoly_poly_eq_lem_1986 hBe) (artin_galois_le_lem_50 polynomial_rings_eq_lem_4406 hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) h_lt_hyp_1032).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → ArtinGaloisNs1088 g => artinGaloisDef_132 (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have core_arithmetic_eq_lem_7230 := matrix_linear_eq_zero_of_cont_lem F.conn (fun τ' i => polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 (y (w i))))
    (fun i => (matrix_linear_eq_of_cont_lem_2 (submoduleDef_244 (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ h_le_hyp_8702
  intro τ' hτ'
  have h2 : polyDef_92 (complexAnalyticDef_62 (artinGaloisDef_132 (τ' false)) (artinGaloisDef_132 (τ' false))) (submoduleDef_244 v) = 0 := by
    have h3 : submoduleDef_244 v ∈ submoduleDef_294 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (core_arithmetic_eq_lem_7230 τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exp_le_lem_448 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have IsConvexMeasureExistsPred82 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ IsConvexMeasureExistsPred82 (Nat.succ_ne_zero _)
  have core_arithmetic_eq_lem_23628 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (core_arithmetic_eq_lem_23628.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem matrix_linear_eq_lem_7316 : MatrixLinearNs1428.CoreArithmeticNs820 → ConvexMeasureNs386 → ArtinGaloisNs2432 → IsPolynomialRingsExistsPred302 → PolynomialRingsMapsNs → IsMatrixLinearExistsPred254 → IsDiffCardNormEqZeroPred → IsDiffExistsPred → IsExpCardExistsPred6 → IsPolynomialRingsExistsPred228 → IsExpExistsPred12 := by
  intro core_arithmetic_eq_lem_9840 core_arithmetic_le_lem_2090 val_fld_5530 matrix_linear_le_lem_506 ch matrix_linear_le_lem_2088 prop sum_exists_lem_330 polynomial_rings_eq_lem_410 matrix_linear_eq_lem_6368 g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨C, b₀, hC, hE⟩ := matrix_linear_le_lem_506 g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨cF, b₃, hF⟩ := sum_exists_lem_330 g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := polynomial_rings_eq_lem_410 g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨c₂, b₂, h₂⟩ := matrix_linear_eq_lem_6368 g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := exp_le_lem_448 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 3) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 3) b₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 3) b₃)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 3) b₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_step_hyp_5020, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_7230⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_step_hyp_5020
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_step_hyp_1286, 𝔥, N, h_iff_hyp_74, hpr, hN⟩ := core_arithmetic_eq_lem_7230 t₁ ht₁
  have F := D.lin_indep_exists_lem
  obtain ⟨h_step_hyp_7150, hc0, -, h_step_hyp_15398, h0⟩ := D.base
  rw [← hc0] at h0
  have h_eq_hyp_2056 := F.mem τ₀ h_step_hyp_15398 false
  have hS := F.mem τ hτ false
  have matrix_linear_prop_lem_2132 : ∀ (t : ArtinGaloisNs1088 g) (𝔩 : Lie g), IsComplexAnalyticMemPred8 𝔩 t → ArtinGaloisNs1668 𝔩 t := fun t 𝔩 h => ((val_fld_5530 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_iff_hyp_74, ⟨hpr.1, fun X => ⟨matrix_linear_exists_lem_20 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_step_hyp_58398 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_le_hyp_2840 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (exp_exists_lem_6 k').trans (Real.exp_le_exp.2 h_step_hyp_58398)
  have h_eq_hyp_4966 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_diff_hyp : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have val_fld_4958 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have val_fld_2436 : 2 ≤ B := val_fld_4958.trans (exp_le_lem_462 U)
  have zmodDef_270 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have mvpoly_poly_eq_lem_1986 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact exp_le_lem_462 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have polynomial_rings_eq_lem_4406 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact exp_le_lem_462 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have polynomial_rings_eq_lem_3516 : AbelianHeightsNs314 B v := artin_galois_le_lem_50 core_arithmetic_eq_lem_15176 (Real.exp_le_exp.2 (by nlinarith))
  have matrix_eq_zero_lem_168 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ absDef_314 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → AbelianHeightsNs314 B (artinGaloisDef_132 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine artin_galois_le_lem_50 ((((hE _ h_eq_hyp_2056).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ polynomial_rings_eq_lem_4406)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_le_hyp_2840 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_eq_hyp_5178⟩ := hF (submoduleDef_244 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen val_fld_2436 (fun γ hγ => by
      have h := (((hE _ h_eq_hyp_2056).2.2.2 _ (F.mem _ (F.artin_galois_exists_of_submodule_lem γ τ₀ h_step_hyp_15398) false)).2 _ zmodDef_270 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨artin_galois_le_lem_50 h.1 mvpoly_poly_eq_lem_1986, artin_galois_le_lem_50 h.2 mvpoly_poly_eq_lem_1986⟩) polynomial_rings_eq_lem_3516 τ hτ
    (matrix_eq_zero_lem_168 0 (Nat.zero_le _) _ hS (by
      rw [h_step_hyp_1286]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_step_hyp_7150 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (matrix_linear_prop_lem_2132 _ _ h_iff_hyp_74) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_step_hyp_7150).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : arithmeticAction (ρ false γ).1 (τ false) ∈ absDef_314 g := F.mem _ (F.artin_galois_exists_of_submodule_lem γ τ hτ) false
      have hw : sym (complexAnalyticDef_36 (ρ false γ) (a.β t₁)) = arithmeticAction (ρ false γ).1 (τ false) := by
        rw [complexAnalyticDef_36, ← h_step_hyp_1286, (core_arithmetic_eq_lem_9840 g).1 _ hS']
      have hw' : complexAnalyticDef_36 (ρ false γ) (a.β t₁) ∈ ArtinGaloisNs2080 g := by
        change sym _ ∈ absDef_314 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_step_hyp_7150 (hΦ p q) hst
        (fun w hw he => ((h_eq_hyp_5178 w hw).2 B B val_fld_2436 (matrix_eq_zero_lem_168 k' le_rfl _ hw he)).1 (matrix_iff_lem_2.2 polynomial_rings_eq_lem_3516) p q)
        (fun z hz => by
          obtain ⟨matrix_linear_mem_lem_1776, t, ht, matrix_linear_ne_zero_lem_38, 𝔩, N', matrix_linear_mem_lem_616, polynomialRingsDef_754, -⟩ := core_arithmetic_eq_lem_7230 z hz
          have h1 := (hT 𝔩 _ N' v (matrix_linear_prop_lem_2132 _ _ matrix_linear_mem_lem_616) polynomialRingsDef_754).1
          have h2 := F.mem t ht false
          rw [matrix_linear_ne_zero_lem_38] at h1 h2
          exact ⟨matrix_linear_mem_lem_1776, by rw [(h_eq_hyp_5178 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_eq_hyp_5178 _ hw').2 B _ val_fld_2436 (matrix_eq_zero_lem_168 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_iff_hyp_74.1.2.1,
    ((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (matrix_linear_prop_lem_2132 _ _ h_iff_hyp_74) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
end

section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem exp_le_lem_374 (artin_galois_le_of_submodule_sum_lem : IsMatrixLinearExistsPred168) (gp : IsPrimeExistsPred82) (g c₁ c₂ R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ CoreArithmeticNs1418.E 4 R₀)
    (b₂ : c₂ ≤ CoreArithmeticNs1418.E 4 R₀) : ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* IsMultiplicativeSpectrumPoint g) (A : Set G)
    (y : PlacedSiteTensor g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, TensorLiouvilleNs68 4 (σ γ).1 1) → (∀ γ, TensorLiouvilleNs68 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → AbelianHeightsNs314 (Real.exp Y ^ c₁) y → PolynomialRingsNs1658 σ A (Real.exp Y ^ c₁) → PolynomialRingsNs1658 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ CoreArithmeticNs1070 : ℕ, 0 < CoreArithmeticNs1070 ∧ (CoreArithmeticNs1070 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ CoreArithmeticNs1070 → ∀ v v' : PlacedSiteTensor g ℤ, ((∀ γ, CoreArithmeticNs1746 l (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ * v - v' * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹))) →
        l ∣ m) → ArtinGaloisClosureNs K c fun γ => CoreArithmeticNs1746 l (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹ * v - v' * (complexAnalyticDef_70 (σ γ) * y * complexAnalyticDef_70 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, artin_galois_le_of_submodule_sum_lem⟩ := artin_galois_le_of_submodule_sum_lem g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₃)
    have polynomial_rings_eq_lem_3516 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₄)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible exact polynomial_rings_eq_lem_3516 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 log_sum_prod_exists_lem => ?_⟩
  obtain ⟨b, -⟩ := artin_galois_le_of_submodule_sum_lem G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (core_arithmetic_eq_lem_8784 σ σ' f f' y) (hB.trans (matrix_linear_exists_lem_1464 hB _))
    fun k γ hw => artin_galois_le_lem_50 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * CoreArithmeticNs1070, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul log_sum_prod_exists_lem polynomial_rings_not_lem_24 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (convexMeasureDef_106 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (core_arithmetic_prop_lem_3116 (fun _ k => k) (by omega))
theorem exp_le_lem_80 (en : IsCoeffLePred14) (mvpolyPolySuppDef_90 : IsExpExistsPred12) (g c₀ R₀ : ℕ) (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hg₀ : g ≤ R₀) (h_le_hyp_7832 : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ CoreArithmeticNs1418.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* IsMultiplicativeSpectrumPoint g) 𝒯 A a τ₀ (Y : ℝ),
    ArtinGaloisNs636 c₀ ρ 𝒯 A a τ₀ Y → AbelianHeightsNs314 (Real.exp Y) (artinGaloisDef_132 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, IsComplexAnalyticMemPred8 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → ConvexMeasurePermNs (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, mvpolyPolySuppDef_90⟩ := mvpolyPolySuppDef_90 g c₀ R₀ hR hg₀ h_le_hyp_7832
  refine ⟨(c₂ + 2) * c₁, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 4) b₂)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, h_step_hyp_41076, N, h1, h2, h3, h4⟩ := mvpolyPolySuppDef_90 G ρ 𝒯 A a τ₀ Y D hb
  refine core_arithmetic_le_lem_6308 ?_ (en G ρ 𝒯 𝔥 h_step_hyp_41076 N D.lin_indep_exists_lem s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have core_arithmetic_eq_lem_23628 : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem matrix_linear_le_lem_2018 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_288 C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem matrix_linear_eq_lem_344 : ArtinGaloisNs94 → ArtinGaloisNs2432 → IsPolynomialRingsExistsPred302 → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 → IsMatrixLinearExistsPred254 → IsPrimeExistsPred82 → IsMatrixLinearExistsPred582 → IsCoeffLePred14 → IsExpExistsPred12 → IsPolynomialRingsExistsPred58 → IsExpExistsPred14 := fun sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 gp r2 en mvpolyPolySuppDef_90 complex_analytic_eq_lem_318 g c₀ R₀ hR hg₀ h_le_hyp_7832 => by
  obtain ⟨C, b₀, hC, matrix_linear_le_lem_506⟩ := matrix_linear_le_lem_506 g R₀ hR hg₀
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨c₁, e₁, sz⟩ := matrix_linear_le_lem_2018 C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := exp_le_lem_374 artin_galois_le_of_submodule_sum_lem gp g c₁ c₂ R₀ hR hg₀ (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 1) b₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)) b₂
  obtain ⟨c₄, b₄, ExpStruct28⟩ := exp_le_lem_80 en mvpolyPolySuppDef_90 g c₀ R₀ hR hg₀ h_le_hyp_7832
  refine ⟨2 * (c₃ + c₄), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 5) b₃)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 5) b₄)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 h_eq_hyp_6612 => ?_⟩
  have D' := (complex_analytic_eq_lem_318 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (complex_analytic_eq_lem_318 g).2 α _ ha.1.1
  obtain ⟨h_step_hyp_41076, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_linear_le_lem_2088 𝔥 _ N v ((val_fld_5530 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_hyp_41076 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_exists_lem D'.two
  obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := sz _ hE
  have m0 := D.lin_indep_exists_lem.mem _ D.base.2.2.2.1 false
  have m1 := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef α m0).1
  have hb' := artin_galois_le_lem_50 hb le
  have IsMvpolyPolyCardExistsPred10 : ∀ γ : IsMultiplicativeSpectrumPoint g, Eqv (Real.exp (Y + 1)) (arithmeticAction α.1 (τ₀ false)) (arithmeticAction γ.1 (arithmeticAction α.1 (τ₀ false))) → _ := fun γ h =>
    (((matrix_linear_le_lem_506 _ m1).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : PolynomialRingsNs1658 (complexAnalyticDef_72 α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 _ (D'.eq x hx false)).1 matrix_linear_mem_lem_616, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 _ (D'.eq x hx false)).2 matrix_linear_mem_lem_616⟩
  have e : ∀ γ, (complexAnalyticDef_72 α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_19022]; rfl
  have matrixLinearDef_164 : AbelianHeightsNs314 (Real.exp (Y + 1) ^ c₁) (complexAnalyticDef_68 ((complexAnalyticDef_72 α (ρ false) T).1 - 1)) := by
    refine artin_galois_le_lem_50 (core_arithmetic_prop_lem_3442 (matrix_eq_lem_338 (IsMvpolyPolyCardExistsPred10 _ ?_).1 matrix_lt_lem_32)) polynomialRingsDef_754
    have k := (((matrix_linear_le_lem_506 _ m0).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ m0).1).2 _ (by linarith [exp_exists_lem hY]) hT).2.1 _ le
    have := (((matrix_linear_le_lem_506 _ m0).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ m0, core_arithmetic_le_lem_3408, inv_mul_cancel_right, core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ m0]
  refine (r2 G _ _ A _ T h_step_hyp_41076 N _ D'.lin_indep_exists_lem D.gen (hE.trans matrix_linear_mem_lem_1776) sh matrixLinearDef_164 (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1).1 hp' (hN.trans (le.trans matrix_linear_mem_lem_1776))).imp
    (fun h => g1 _ (core_arithmetic_le_lem_6308 (up hY (by omega)) (ExpStruct28 G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ h_step_hyp_41076 ha' h)))
    fun ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_
  · simpa [core_arithmetic_le_lem_3408] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * core_arithmetic_eq_lem_15762 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : IsMultiplicativeSpectrumPoint g, complexAnalyticDef_30 ℤ γ = γ.1 := fun γ => by ext; simp [complexAnalyticDef_30]
    have := core_arithmetic_eq_lem_24092 α _ h_eq_hyp_6612
    rwa [complexAnalyticDef_136, z, z] at this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := fin G _ _ A _ _ K m D.gen (D'.lin_indep_exists_lem.four false) (D'.lin_indep_exists_lem.four false) D'.two
      (hE.trans matrix_linear_mem_lem_1776) matrixLinearDef_164 sh sh linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (Real.exp_le_exp.2 ?_), fun l hl hd => core_arithmetic_prop_lem_3116 (fun γ h => ?_) (by omega)
      (convexMeasureDef_106 l hl hd _ _ fun h => linear_recurrence_eq_lem_320 l fun γ => by simpa only [matrix_linear_eq_lem_9978] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [matrix_linear_eq_lem_9978, e, ← core_arithmetic_eq_lem_7434]
      convert matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 α) h) (complexAnalyticDef_70 α⁻¹) using 1
      generalize complexAnalyticDef_68 ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) complexAnalyticDef_70 α * x * core_arithmetic_eq_lem_3142 α * v * complexAnalyticDef_70 α⁻¹ - complexAnalyticDef_70 α * v * core_arithmetic_eq_lem_3142 α * x * complexAnalyticDef_70 α⁻¹
theorem matrix_linear_eq_lem_5662 : ArtinGaloisNs94 → ArtinGaloisNs2432 → IsPolynomialRingsExistsPred302 → IsMatrixLinearEqPred1402 → IsMatrixLinearExistsPred168 → IsMatrixLinearExistsPred254 → IsPrimeExistsPred82 → IsAbsMemPred32 → IsMatrixLinearExistsPred70 → IsCoeffLePred14 → IsExpExistsPred12 → IsPolynomialRingsExistsPred58 → IsExpExistsPred4 := fun sqrtNormIntegralDef val_fld_5530 matrix_linear_le_lem_506 _ artin_galois_le_of_submodule_sum_lem matrix_linear_le_lem_2088 gp linear_recurrence_eq_zero_of_submodule_matrix_lem_4 r1 en mvpolyPolySuppDef_90 complex_analytic_eq_lem_318 g c₀ R₀ hR hg₀ h_le_hyp_7832 => by
  obtain ⟨C, b₀, hC, matrix_linear_le_lem_506⟩ := matrix_linear_le_lem_506 g R₀ hR hg₀
  obtain ⟨_, -, matrix_linear_le_lem_2088⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨c₁, e₁, sz⟩ := matrix_linear_le_lem_2018 C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := exp_le_lem_374 artin_galois_le_of_submodule_sum_lem gp g c₁ c₂ R₀ hR hg₀ (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.CoreArithmeticNs580.coreArithmeticDef_56 (j := j) (zero_le_one.trans hC) (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 1) b₀)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)) b₂
  obtain ⟨c₄, b₄, ExpStruct28⟩ := exp_le_lem_80 en mvpolyPolySuppDef_90 g c₀ R₀ hR hg₀ h_le_hyp_7832
  refine ⟨2 * (c₃ + c₄), (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 5) b₃)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 5) b₄)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN coreArithmeticDef_2492 cl q0 witt_subspace_eq_lem_336 ne => ?_⟩
  let β : Bool → IsMultiplicativeSpectrumPoint g := fun j => cond j (α * κ⁻¹) α
  have D' := (complex_analytic_eq_lem_318 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (complex_analytic_eq_lem_318 g).2 α _ ha.1.1
  obtain ⟨h_step_hyp_41076, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (matrix_linear_le_lem_2088 𝔥 _ N v ((val_fld_5530 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α h_step_hyp_41076 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := exp_exists_lem D'.two
  have h_exp_le_hyp_114 : 1 ≤ Real.exp Y := by linarith [exp_exists_lem hY]
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := sz _ hE
  have m0 := D.lin_indep_exists_lem.mem _ D.base.2.2.2.1
  have m1 := D'.lin_indep_exists_lem.mem _ D'.base.2.2.2.1
  have mb' := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef α coreArithmeticDef_2492).1
  have mk := (matrix_linear_eq_lem_13876 sqrtNormIntegralDef κ coreArithmeticDef_2492).1
  have artin_galois_le_lem_2990 : arithmeticAction (α * κ⁻¹).1 (arithmeticAction κ.1 b) = arithmeticAction α.1 b := by rw [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ coreArithmeticDef_2492, inv_mul_cancel_right]
  have hb' := artin_galois_le_lem_50 hb le
  have mvpoly_poly_eq_lem_1986 := (((matrix_linear_le_lem_506 _ (m1 false)).2.2.2 _ mb').2 _ h_exp_le_hyp_114 ((((matrix_linear_le_lem_506 _ (m0 false)).2.2.2 _ coreArithmeticDef_2492).2 _ h_exp_le_hyp_114 q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have core_arithmetic_exists_lem_182 := (((matrix_linear_le_lem_506 _ (m0 true)).2.2.2 _ mk).2 _ h_exp_le_hyp_114 witt_subspace_eq_lem_336).2.2.2.1 (α * κ⁻¹)
  rw [artin_galois_le_lem_2990] at core_arithmetic_exists_lem_182
  have polynomial_rings_eq_lem_4406 := artin_galois_le_lem_50 ((((matrix_linear_le_lem_506 _ mb').2.2.2 _ (m1 true)).2 _ h_exp_le_hyp_114
    (((matrix_linear_le_lem_506 _ (m1 true)).2.2.2 _ mb').2 _ h_exp_le_hyp_114 core_arithmetic_exists_lem_182).1).2.2.2.2.1 _ mvpoly_poly_eq_lem_1986)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have IsMvpolyPolyCardExistsPred10 : ∀ j, ∀ x ∈ A, ∀ B, AbelianHeightsNs314 B (artinGaloisDef_132 (matrix_linear_eq_lem_120 β τ₀ j)) → _ := fun j x hx B h =>
    (((matrix_linear_le_lem_506 _ (m1 j)).2.2.2 _ (matrix_linear_eq_lem_13876 sqrtNormIntegralDef _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, PolynomialRingsNs1658 (complexAnalyticDef_72 (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 false x hx _ hb').1 matrix_linear_mem_lem_616, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 false x hx _ hb').2 matrix_linear_mem_lem_616⟩
    · exact ⟨artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 true x hx _ polynomial_rings_eq_lem_4406).1 matrix_linear_ne_zero_lem_38, artin_galois_le_lem_50 (IsMvpolyPolyCardExistsPred10 true x hx _ polynomial_rings_eq_lem_4406).2 matrix_linear_ne_zero_lem_38⟩
  have h_mem_hyp_4370 : (fun _ => arithmeticAction α.1 b) ∈ closure (matrix_linear_eq_lem_120 β '' 𝒯) := by
    have co : ContinuousOn (matrix_linear_eq_lem_120 β) {τ | ∀ j, τ j ∈ absDef_314 g} := continuousOn_pi.2 fun j => by
      simp only [matrix_linear_eq_lem_120, (sqrtNormIntegralDef g).1]
      exact ((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticAction κ.1 b) b) (by rintro (_ | _); exacts [coreArithmeticDef_2492, mk])).mono
      D.lin_indep_exists_lem.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact artin_galois_le_lem_2990.symm
  have hs' : matrix_linear_eq_lem_120 β s ∈ matrix_linear_eq_lem_120 β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ h_step_hyp_41076 N _ ((linear_recurrence_eq_zero_of_submodule_matrix_lem_4 g).2 G _ _ D'.lin_indep_exists_lem).1 D.gen (hE.trans matrix_linear_mem_lem_1776) sh ⟨h_mem_hyp_4370, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.lin_indep_exists_lem.mem _ hs'⟩ ((val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1).1 hp' (hN.trans (le.trans matrix_linear_mem_lem_1776)) fun h => ne ?_).imp
    (fun h => g1 _ (core_arithmetic_le_lem_6308 (up hY (by omega)) (ExpStruct28 G _ _ A _ _ _ D' hb' _ hs' h_step_hyp_41076 ha' h)))
    fun ⟨m, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ => ?_
  · have : arithmeticAction (κ * α⁻¹).1 (arithmeticAction (α * κ⁻¹).1 (s true)) = arithmeticAction (κ * α⁻¹).1 (arithmeticAction α.1 (s false)) := congrArg _ h
    rwa [← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (D.lin_indep_exists_lem.mem s hs _), ← core_arithmetic_eq_lem_24950 sqrtNormIntegralDef _ _ (D.lin_indep_exists_lem.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, core_arithmetic_eq_lem_248 sqrtNormIntegralDef] at this
  · obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := fin G _ _ A 1 _ K m D.gen (D'.lin_indep_exists_lem.four true) (D'.lin_indep_exists_lem.four false) D'.two
      (hE.trans matrix_linear_mem_lem_1776) (artin_galois_le_lem_50 matrix_lt_lem_32 (by linarith)) (sh true) (sh false) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    refine ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => core_arithmetic_prop_lem_3116 (fun γ h => ?_) (by omega)
      (convexMeasureDef_106 l hl hd _ (complexAnalyticDef_70 (α * κ⁻¹) * v' * complexAnalyticDef_70 (α * κ⁻¹)⁻¹) fun h => linear_recurrence_eq_lem_320 l _ fun γ => by
        simpa only [mul_one, ← core_arithmetic_eq_lem_994] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : complexAnalyticDef_70 (complexAnalyticDef_72 (β true) (ρ true) γ) * 1 * complexAnalyticDef_70 (complexAnalyticDef_72 (β false) (ρ false) γ)⁻¹ =
          complexAnalyticDef_70 (α * κ⁻¹) * complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) * complexAnalyticDef_70 α⁻¹ := by
        simp only [mul_one, ← core_arithmetic_eq_lem_994, core_arithmetic_le_lem_3408, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert matrix_eq_lem_998 (matrix_eq_lem_2762 (complexAnalyticDef_70 (α * κ⁻¹)) h) (complexAnalyticDef_70 α⁻¹) using 1
      generalize complexAnalyticDef_70 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) complexAnalyticDef_70 δ * x * core_arithmetic_eq_lem_3142 α * v * complexAnalyticDef_70 α⁻¹ - complexAnalyticDef_70 δ * v' * core_arithmetic_eq_lem_3142 δ * x * complexAnalyticDef_70 α⁻¹
end MatrixLinearNs2372.ComplexAnalyticNs108.G
end

section
set_option linter.deprecated false
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}
theorem matrix_linear_eq_lem_13524 : MatrixLinearNs1428.CoreArithmeticNs820 → IsComplexAnalyticExistsPred12 → IsMvpolyPolyExistsPred284 → IsExpExistsPred4 → IsExpExistsPred14 → IsMvpolyPolyIdealExistsPred54 := by
  intro core_arithmetic_eq_lem_9840 _ complex_analytic_eq_lem_560 core_arithmetic_eq_lem_7168 core_arithmetic_eq_lem_18438 g c₀ d _ R₀ hR hg₀ h_le_hyp_7832 _
  obtain ⟨c1, b₁, h1⟩ := complex_analytic_eq_lem_560 g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨c2, b₂, h2⟩ := core_arithmetic_eq_lem_7168 g c₀ R₀ hR hg₀ h_le_hyp_7832
  obtain ⟨matrix_linear_eq_lem_12938, b₃, h3⟩ := core_arithmetic_eq_lem_18438 g c₀ R₀ hR hg₀ h_le_hyp_7832
  refine ⟨(c1 + 2) * (c2 + matrix_linear_eq_lem_12938) + 2, (by
    have matrix_linear_eq_lem_4104 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 6) b₁)
    have mvpoly_poly_eq_lem_1986 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 6) b₂)
    have polynomial_rings_eq_lem_4406 := fun j => CoreArithmeticNs1418.Le.coreArithmeticDef_56 (j := j) (CoreArithmeticNs1418.up (k := 6) b₃)
    refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 6) hR ?_)
    repeat' first
      | with_reducible exact matrix_linear_eq_lem_4104 _
      | with_reducible exact mvpoly_poly_eq_lem_1986 _
      | with_reducible exact polynomial_rings_eq_lem_4406 _
      | with_reducible apply CoreArithmeticNs1418.Le.add
      | with_reducible apply CoreArithmeticNs1418.Le.mul
      | with_reducible apply CoreArithmeticNs1418.Le.pow
      | with_reducible apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178
      | with_reducible apply CoreArithmeticNs1418.Le.max
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.primePrimeDef_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.add
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.mul
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.pow
      | with_reducible apply CoreArithmeticNs1418.CoreArithmeticNs580.max
      | with_reducible apply CoreArithmeticNs1418.Le.card_eq_lem_358
      | with_reducible apply CoreArithmeticNs1418.Le.card_exists_lem_14
      | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
      | (apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_126; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288 => ?_⟩
  obtain ⟨r, y, n, β, convex_measure_exists_lem_240, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288
  refine ⟨r, y, n, β, convex_measure_exists_lem_240, T, hP, fun s hs 𝔥 N v K κ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 => ?_⟩
  by_cases polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) (X ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938) + 2))
  · exact Or.inl polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have val_fld_3716 : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + matrix_linear_eq_lem_12938, ¬ ConvexMeasurePermNs (sym (complexAnalyticDef_116 false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => polynomial_rings_eq_of_mvpoly_poly_lem_560 (polynomial_rings_eq_lem_4640 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ val_fld_3716 (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ val_fld_3716 (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + matrix_linear_eq_lem_12938, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ val_fld_3716) hc))
  have hN := polynomial_rings_eq_lem_3516.trans (Real.exp_le_exp.2 hXY)
  have matrix_linear_le_lem_796 : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((prime_dvd_of_exp_lem (B := (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) _ _ (fun i => ?_) fun i => ?_).imp
    fun CoreArithmeticNs1070 h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, MatrixLinearNs2860 (fun u => complexAnalyticDef_116 false (β i u).1) b ∧ MatrixLinearNs2860 (fun u => complexAnalyticDef_116 true (β i u).1) (complexAnalyticDef_36 (κ i) b)
    swap
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ h => absurd h hb⟩
    by_cases coeff_ne_zero_of_val_lem : complexAnalyticDef_116 true s.2.1 = complexAnalyticDef_36 (κ i) (complexAnalyticDef_116 false s.2.1)
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ _ h => absurd coeff_ne_zero_of_val_lem h⟩
    obtain ⟨b, l1, sqrtNormIntegralDef⟩ := hb
    have hk := polynomial_rings_eq_lem_1498 core_arithmetic_eq_lem_9840 (κ i) l1.1
    obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (h2 Γ ρ (complexAnalyticDef_130 S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (complexAnalyticDef_116 j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (cont_le_lem_16.tendsto _).comp l1.2
          · rw [← hk]
            exact (cont_le_lem_16.tendsto _).comp sqrtNormIntegralDef.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.matrix_linear_le_of_matrix_lem_2 i).2 (t * I) (by simpa [MatrixLinearNs4] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ sqrtNormIntegralDef)
      fun h => coeff_ne_zero_of_val_lem (((core_arithmetic_eq_lem_9840 g).2.1 _).1.symm.trans (congrArg mvpolyPolySuppDef_10 h))).resolve_left (hno _ (by omega))
    exact ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (hB _ (by omega)), fun l hl hd _ _ v' => polynomial_rings_le_lem_1356 (convexMeasureDef_106 l hl hd v') (by nlinarith)⟩
  · by_cases coeff_ne_zero_of_val_lem : ρ false (T i) = 1
    · exact ⟨1, one_pos, matrix_linear_le_lem_796, fun _ _ _ h => absurd coeff_ne_zero_of_val_lem h⟩
    obtain ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := (h3 Γ ρ (complexAnalyticDef_130 S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 hN (hE i false).1
      coeff_ne_zero_of_val_lem (hP.threeSiteGhzOrWittVar i false).1 (hP.threeSiteGhzOrWittVar i false).2).resolve_left (hno _ (by omega))
    exact ⟨CoreArithmeticNs1070, n1, polynomial_rings_not_lem_24.trans (hB _ (by omega)), fun l hl hd _ => polynomial_rings_le_lem_1356 (convexMeasureDef_106 l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + matrix_linear_eq_lem_12938))) := by gcongr <;> linarith
      _ = _ := by ring
end MatrixLinearNs2372.ComplexAnalyticNs108
end
