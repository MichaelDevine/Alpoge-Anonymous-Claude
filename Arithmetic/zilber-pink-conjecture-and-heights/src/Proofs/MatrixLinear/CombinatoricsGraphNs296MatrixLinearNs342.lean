import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.MatrixLinear.MatrixLinearNs1940MatrixEq1324
import Proofs.LinearRecurrence.MatrixLinearNs440MatrixIff46

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.CombinatoricsGraphNs296
open Matrix PureShimura.L PureShimura.MatrixLinearNs806.MatrixLinearNs1940
variable {D : PolynomialRingsNs280} {W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} {N : ℝ} {e : CoreArithmeticNs1920 D.n ℝ} {w t y : IsPolynomialRingsEqPred490 D.n ℝ}

structure MatrixLinearNs342 (D : PolynomialRingsNs280) (W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)) (N : ℝ) (e : CoreArithmeticNs1920 D.n ℝ) : Prop where
  mem : ∀ w, e *ᵥ w ∈ W
  matrix_linear_eq_lem_5210 : ∀ w, ∀ z ∈ W, (e *ᵥ w) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = N * (w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z)
  nd : ∀ w ∈ W, (∀ z ∈ W, w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = 0) → w = 0
theorem MatrixLinearNs342.polynomial_rings_exists_lem (h : MatrixLinearNs342 D W N e) (m : w ∈ W) : e *ᵥ w = N • w := sub_eq_zero.1 (h.nd _ (sub_mem (h.mem w) (W.smul_mem _ m))
  fun _ k => by rw [sub_dotProduct, h.matrix_linear_eq_lem_5210 w _ k, smul_dotProduct, smul_eq_mul, sub_self])
theorem MatrixLinearNs342.sum_iff_lem (h : MatrixLinearNs342 D W N e) (k : ∀ z ∈ W, ad D.L ℝ t *ᵥ z ∈ W) : Commute e (ad D.L ℝ t) := ext_iff_mulVec.2 fun z => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact sub_eq_zero.1 (h.nd _ (sub_mem (h.mem _) (k _ (h.mem z))) fun u m => by
    rw [sub_dotProduct, h.matrix_linear_eq_lem_5210 _ u m, matrix_eq_lem_1636, matrix_eq_lem_1636, h.matrix_linear_eq_lem_5210 _ _ (k u m), mul_neg, sub_self])
theorem MatrixLinearNs342.mvpolyPolyDef_720 (h : MatrixLinearNs342 D W N e) (k : ∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) : Commute e (matrixDef_210 D.L y) :=
  (Commute.one_right e).add_right (((h.sum_iff_lem k).pow_right 2).smul_right _)
theorem matrix_linear_eq_zero_lem_1700 {n : ℕ} {Q M M' : CoreArithmeticNs1920 n ℝ} (h : Q.PosDef) (s : Mᵀ * Q = Q * M') :
    0 ≤ (M' * M).trace ∧ ((M' * M).trace = 0 → M = 0) := by
  obtain ⟨P, P', -, e1, e2, -⟩ := matrix_exists_lem_154 (T := 1) h (by rw [transpose_one, one_mul, mul_one])
  have matrix_linear_eq_lem_9940 := mul_eq_one_comm.1 e1
  have matrix_linear_eq_lem_662 : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, matrix_linear_eq_lem_9940, transpose_one]
  rw [show (M' * M).trace = ((P' * M * P)ᴴ * (P' * M * P)).trace by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      show Pᵀ * (Mᵀ * P'ᵀ) * (P' * M * P) = P' * (M' * M) * P by
        linear_combination (norm := noncomm_ring) Pᵀ * s * M * P - Pᵀ * Mᵀ * e2 * M * P + Pᵀ * e2 * M' * M * P +
          matrix_linear_eq_lem_662 * P' * M' * M * P, trace_mul_cycle, e1, one_mul]]
  exact ⟨(posSemidef_conjTranspose_mul_self _).trace_nonneg, fun z => by
    linear_combination (norm := noncomm_ring) P * trace_conjTranspose_mul_self_eq_zero_iff.1 z * P' - e1 * M * P * P' -
      M * e1⟩
theorem matrix_linear_eq_zero_lem_1694 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) {r : CoreArithmeticNs1920 D.n ℝ} (s : rᵀ * matrixMatrixDef_250 D.L y = matrixMatrixDef_250 D.L y * r) (i : r * r = r) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    (ad D.L ℝ (matrixDef_210 D.L y *ᵥ x) * ad D.L ℝ x * r).trace ≤ 0 ∧
      ((ad D.L ℝ (matrixDef_210 D.L y *ᵥ x) * ad D.L ℝ x * r).trace = 0 → ad D.L ℝ x * r = 0) := by
  have a := matrix_linear_eq_lem_8440 h.1 (matrixDef_210 D.L y *ᵥ x)
  rw [coeff_abs_eq_zero_lem h] at a
  have k := matrix_linear_eq_zero_lem_1700 (M := ad D.L ℝ x * r) (M' := -(r * ad D.L ℝ (matrixDef_210 D.L y *ᵥ x))) (matrix_linear_eq_lem_5762 h) (by
    rw [transpose_mul]
    simp only [matrixMatrixDef_250] at s ⊢
    linear_combination (norm := noncomm_ring) -(rᵀ * matrix_linear_eq_lem_290 (L := D.L) x * matrixDef_210 D.L y) - rᵀ * matrix_linear_mem_lem_2370 D.L ℝ * a -
      s * ad D.L ℝ (matrixDef_210 D.L y *ᵥ x))
  rwa [neg_mul, trace_neg, neg_nonneg, neg_eq_zero, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, i, ← mul_assoc] at k

theorem matrix_linear_prop_of_matrix_lem {U V : MatrixLinearNs1520 D.n} (coreArithmeticDef_426 : D.ArtinGaloisNs1668 U y) (matrix_linear_le_lem_84 : D.ArtinGaloisNs1668 V y) (le : V ≤ U)
    (id : ∀ x ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ x *ᵥ z ∈ matrixLinearDef_666 V) (pf : D.deriv_sum_eq_of_coeff_lem V = V) {p T : CoreArithmeticNs1920 D.n ℝ} {d : ℝ} (MatrixLinearNs996 : N ≠ 0)
    (d0 : d ≠ 0) (E : MatrixLinearNs342 D (matrixLinearDef_666 U) N e) (P : MatrixLinearNs342 D (matrixLinearDef_666 V) 1 p) (hT : ∀ a b, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ T *ᵥ b =
      d * (ad D.L ℝ (e *ᵥ a) * ad D.L ℝ (e *ᵥ b) * p).trace) : p * T = T ∧ (∀ c, T *ᵥ c = 0 → p *ᵥ c = 0) ∧
    Tᵀ * matrixMatrixDef_250 D.L y = matrixMatrixDef_250 D.L y * T ∧ ∀ μ x, x ≠ 0 → T *ᵥ x = μ • x → |μ| ≤ |d| * N ^ 2 := by
  have h : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ coreArithmeticDef_426.1
  have u := (isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℝ) h).isUnit
  have l := matrix_linear_iff_lem_238.2 le
  have c1 := fun a => P.sum_iff_lem (id _ (E.mem a))
  have c2 := P.mvpolyPolyDef_720 (matrix_linear_mem_of_submodule_lem_232 matrix_linear_le_lem_84.2.2)
  have matrix_linear_eq_lem_12938 := E.mvpolyPolyDef_720 (matrix_linear_mem_of_submodule_lem_232 coreArithmeticDef_426.2.2)
  have polynomialRingsDef_692 : ∀ a b, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ p *ᵥ b = (p *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ b := fun a b => by
    rw [matrix_linear_eq_lem_2948 _ b, ← one_mul (b ⬝ᵥ _), ← P.matrix_linear_eq_lem_5210 b _ (P.mem a), matrix_linear_eq_lem_2948 (p *ᵥ b), P.matrix_linear_eq_lem_5210 a _ (P.mem b), one_mul]
  have ii : p * p = p := ext_iff_mulVec.2 fun a => by rw [← mulVec_mulVec, P.polynomial_rings_exists_lem (P.mem a), one_smul]
  have matrix_linear_mem_lem_1776 : ∀ a, ad D.L ℝ (e *ᵥ p *ᵥ a) * p = ad D.L ℝ (e *ᵥ a) * p := fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec b, ← mulVec_mulVec b]
    refine sub_eq_zero.1 (P.nd _ (sub_mem (id _ (E.mem _) _ (P.mem b)) (id _ (E.mem _) _ (P.mem b))) fun z m => ?_)
    have k := id _ (l (P.mem b)) z m
    rw [sub_dotProduct, matrix_eq_lem_1910, matrix_eq_lem_1910 (e *ᵥ a), neg_dotProduct, neg_dotProduct, matrix_eq_lem_1636, matrix_eq_lem_1636, E.matrix_linear_eq_lem_5210 _ _ (l k),
      E.matrix_linear_eq_lem_5210 _ _ (l k), P.matrix_linear_eq_lem_5210 _ _ k, one_mul, sub_self]
  have t1 : p * T = T := u.mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, polynomialRingsDef_692, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _),
      ← (c1 b).eq, ← mul_assoc (ad D.L ℝ _), ← mul_assoc (ad D.L ℝ _), matrix_linear_mem_lem_1776])
  have t2 : T * p = T := u.mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hT, hT, mul_assoc (ad D.L ℝ _), mul_assoc (ad D.L ℝ _), matrix_linear_mem_lem_1776])
  have witt_subspace_eq_lem_336 : ∀ a b, a ⬝ᵥ matrixMatrixDef_250 D.L y *ᵥ b = -((matrixDef_210 D.L y *ᵥ a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ b) := fun a b => by
    rw [matrixMatrixDef_250, ← matrix_linear_eq_lem_3284 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s : pᵀ * matrixMatrixDef_250 D.L y = matrixMatrixDef_250 D.L y * p := mvpoly_poly_coeff_eq_lem_76 fun a b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, witt_subspace_eq_lem_336, witt_subspace_eq_lem_336, polynomialRingsDef_692, mulVec_mulVec a p, c2.eq,
      mulVec_mulVec a]
  have g : ∀ x ∈ matrixLinearDef_666 V, x ⬝ᵥ matrixMatrixDef_250 D.L y *ᵥ T *ᵥ x =
      d * N ^ 2 * -(ad D.L ℝ (matrixDef_210 D.L y *ᵥ x) * ad D.L ℝ x * p).trace := fun x m => by
    rw [witt_subspace_eq_lem_336, hT, mulVec_mulVec, matrix_linear_eq_lem_12938.eq, ← mulVec_mulVec, E.polynomial_rings_exists_lem (l m), mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, smul_mul_smul_comm,
      smul_mul_assoc, trace_smul, smul_eq_mul]
    ring
  refine ⟨t1, fun c z => P.nd _ (P.mem c) fun x m => ?_, mvpoly_poly_coeff_eq_lem_76 fun a b => ?_, fun μ x x0 k => ?_⟩
  · have k := g _ (P.mem c)
    rw [mulVec_mulVec c T, t2, z, mulVec_zero, dotProduct_zero] at k
    replace k := (matrix_linear_eq_zero_lem_1694 h s ii _).2 (neg_eq_zero.1 ((mul_eq_zero.1 k.symm).resolve_left (mul_ne_zero d0 (pow_ne_zero 2 MatrixLinearNs996))))
    refine (toBilin'_apply' _ _ _).symm.trans ((submodule_iff_lem_198 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) (p *ᵥ c)))).2
      (fun v a => ?_) m)
    rw [← pf] at a
    induction a using Submodule.span_induction with
    | mem v a =>
      obtain ⟨a, a1, b, -, rfl⟩ := a
      refine (toBilin'_apply' _ _ _).trans (neg_eq_zero.1 ?_)
      rw [← matrix_linear_eq_lem_6016, ← matrix_eq_lem_1636, matrix_eq_lem_1910, ← one_smul ℝ (matrix_linear_prop_of_prime_lem_26 a), ← P.polynomial_rings_exists_lem (submodule_iff_lem_144 a1), mulVec_mulVec, k, zero_mulVec, neg_zero,
        zero_dotProduct]
    | zero => exact (show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero).symm ▸ zero_mem _
    | add v w _ _ a b => exact (matrix_linear_eq_lem_13676 v w).symm ▸ add_mem a b
    | smul r w _ a => exact (show matrix_linear_prop_of_prime_lem_26 (r • w) = (r : ℝ) • matrix_linear_prop_of_prime_lem_26 w from funext fun i => Rat.cast_mul _ _).symm ▸
        Submodule.smul_mem _ _ a
  · have k : ∀ a, ad D.L ℝ (e *ᵥ matrixDef_210 D.L y *ᵥ a) = matrixDef_210 D.L y * ad D.L ℝ (e *ᵥ a) * matrixDef_210 D.L y := fun a => by
      rw [mulVec_mulVec, matrix_linear_eq_lem_12938.eq, ← mulVec_mulVec, (matrix_linear_eq_lem_8440 h.1).matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_4560 h.1)]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose, witt_subspace_eq_lem_336 a, matrixMatrixDef_250, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, matrix_linear_eq_lem_2948, hT, hT, k, k, mul_assoc (_ * ad D.L ℝ (e *ᵥ a)), mul_assoc (_ * ad D.L ℝ (e *ᵥ a)),
      trace_mul_comm (_ * ad D.L ℝ (e *ᵥ a)) (_ * _ * _), mul_assoc _ p, (c2.mul_right (c1 a)).eq]
    simp only [mul_assoc]
  obtain rfl | core_arithmetic_ne_zero_lem_264 := eq_or_ne μ 0
  · rw [abs_zero]; positivity
  have a := g x (((matrixLinearDef_666 V).smul_mem_iff core_arithmetic_ne_zero_lem_264).1 (by rw [← k, ← t1, ← mulVec_mulVec]; exact P.mem _))
  have b := (matrix_linear_eq_zero_lem_1694 h s ii x).1
  have c := (matrix_linear_eq_zero_lem_1694 h (r := 1 - p) (by rw [transpose_sub, transpose_one, sub_mul, mul_sub, s, one_mul, mul_one])
    (by rw [sub_mul, mul_sub p, ii, one_mul, mul_one, sub_self, sub_zero]) x).1
  have o := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos x0
  rw [mul_sub, mul_one, trace_sub, ← matrix_linear_eq_lem_12614, ← neg_eq_iff_eq_neg.2 (witt_subspace_eq_lem_336 x x)] at c
  rw [star_trivial] at o
  rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at a
  refine le_of_mul_le_mul_right ?_ o
  rw [← abs_of_pos o, ← abs_mul, a, abs_of_pos o, abs_mul, abs_mul, abs_pow, sq_abs, abs_of_nonneg (neg_nonneg.2 b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem polyIdealPrimeDef : CardStruct106 := by
  intro D
  refine ⟨((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) * D.n, fun U V y N coreArithmeticDef_426 matrix_linear_le_lem_84 le id pf deriv_norm_integral_le_lem_2 => ?_⟩
  obtain ⟨v, coreArithmeticDef_584⟩ := MatrixLinearNs806.submodule_exists_lem_24 deriv_norm_integral_le_lem_2
  obtain ⟨M, w, tensorPower⟩ := complex_analytic_exists_lem_92 matrix_linear_le_lem_84
  have M0 : (M : ℝ) ≠ 0 := (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 tensorPower).ne'
  have E : MatrixLinearNs342 D (matrixLinearDef_666 U) N (card_iff_lem_18 v) := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 coreArithmeticDef_584, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 coreArithmeticDef_584 a m, complex_analytic_eq_zero_lem_56 coreArithmeticDef_426⟩
  have P0 : MatrixLinearNs342 D (matrixLinearDef_666 V) M (card_iff_lem_18 w) := ⟨MatrixLinearNs806.MatrixLinearNs160.submoduleAbsDef_2 tensorPower, fun a _ m => MatrixLinearNs806.MatrixLinearNs160.core_arithmetic_eq_lem_192 tensorPower a m, complex_analytic_eq_zero_lem_56 matrix_linear_le_lem_84⟩
  have P : MatrixLinearNs342 D (matrixLinearDef_666 V) 1 ((M : ℝ)⁻¹ • card_iff_lem_18 w) := ⟨fun a => by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (P0.mem a),
    fun a z m => by rw [smul_mulVec, smul_dotProduct, P0.matrix_linear_eq_lem_5210 a z m, smul_eq_mul, inv_mul_cancel_left₀ M0, one_mul], P0.nd⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ S : CoreArithmeticNs1920 D.n ℤ, (card_iff_lem_18 S * ((M : ℝ)⁻¹ • card_iff_lem_18 w)).trace = ((M : ℚ)⁻¹ * (S * w).trace : ℚ) := fun S => by
    rw [mul_smul_comm, trace_smul, ← map_mul, smul_eq_mul, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_intCast]
    exact congrArg _ (MatrixLinearNs806.MatrixLinearNs160.card_abs_le_lem_106 _)
  generalize (M : ℝ)⁻¹ • card_iff_lem_18 w = p at P IsMvpolyPolyCoeffNeZeroPred
  replace id : ∀ x ∈ matrixLinearDef_666 U, ∀ z ∈ matrixLinearDef_666 V, ad D.L ℝ x *ᵥ z ∈ matrixLinearDef_666 V := matrix_linear_mem_of_submodule_lem_100 fun x a z b => submodule_iff_lem_144 (id x a z b)
  obtain ⟨G, hG⟩ : ∃ G : CoreArithmeticNs1920 D.n ℝ, ∀ a b, a ⬝ᵥ G *ᵥ b = (ad D.L ℝ (card_iff_lem_18 v *ᵥ a) * ad D.L ℝ (card_iff_lem_18 v *ᵥ b) * p).trace :=
    ⟨toBilin'.symm (((LinearMap.mul ℝ _).compl₁₂ (matrixDef_478 D.L ℝ ∘ₗ (card_iff_lem_18 v).mulVecLin) (matrixDef_478 D.L ℝ ∘ₗ (card_iff_lem_18 v).mulVecLin)).compr₂
      (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ p)), fun a b => by
        rw [← toBilin'_apply', LinearEquiv.apply_symm_apply]; rfl⟩
  have gi : ∀ i j, ∃ g : ℤ, (g : ℝ) = G i j := fun i j => by
    have s : ∀ i, ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single i 1) = card_iff_lem_18 (ad D.L ℤ (v *ᵥ Pi.single i 1)) := fun i => by
      rw [matrix_sum_eq_lem_24]
      exact congrArg _ (funext fun j => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248])
    have k := hG (Pi.single i 1) (Pi.single j 1)
    have c : p * (ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single i 1) * ad D.L ℝ (card_iff_lem_18 v *ᵥ Pi.single j 1) * p) = _ * _ * p :=
      ext_iff_mulVec.2 fun a => by
        rw [← mulVec_mulVec a p, P.polynomial_rings_exists_lem, one_smul]
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact id _ (E.mem _) _ (id _ (E.mem _) _ (P.mem a))
    rw [s, s, ← map_mul] at c k
    rw [mulVec_single_one, single_one_dotProduct] at k
    exact (MatrixLinearNs2372.MatrixLinearNs440.linear_recurrence_eq_of_matrix_lem_36 _ p _ c (IsMvpolyPolyCoeffNeZeroPred _)).imp fun _ e => e.trans k.symm
  choose g hg using gi
  have matrix_le_lem_204 : card_iff_lem_18 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℝ := rfl
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := matrix_linear_prop_of_matrix_lem coreArithmeticDef_426 matrix_linear_le_lem_84 le id pf (T := card_iff_lem_18 ((matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of g)) (d := (matrix_linear_mem_lem_2370 D.L ℤ).det)
    (MatrixLinearNs806.MatrixLinearNs160.tensorLiouvilleDef_20 coreArithmeticDef_584).ne' (((Int.castRingHom ℝ).map_det _).trans_ne (det_ne_zero_lem_14 D.mem)) E P fun a b => by
      rw [mulVec_mulVec, ← matrix_le_lem_204, ← map_mul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, map_zsmul,
        show card_iff_lem_18 (of g) = G from Matrix.ext hg, smul_mulVec, dotProduct_smul, hG, zsmul_eq_mul]
  generalize (matrix_linear_mem_lem_2370 D.L ℤ).adjugate * of g = T, (matrix_linear_mem_lem_2370 D.L ℤ).det = d at t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 ⊢
  have polynomial_rings_eq_lem_4406 : (2 : ℝ) ≤ N + 2 := le_add_of_nonneg_left N.cast_nonneg
  obtain ⟨N', k, S, n0, n1, -, polynomial_rings_not_lem_24⟩ := MatrixLinearNs2372.MatrixLinearNs440.matrix_card_exists_of_norm_lem T ((N + 2) ^ (d.natAbs + 2)) (one_le_pow₀ (one_le_two.trans polynomial_rings_eq_lem_4406))
    fun z hz => by
      obtain ⟨x, x0, hx⟩ := (MatrixLinearNs2372.MatrixLinearNs440.norm_le_of_matrix_abs_lem_2 _ z).1 hz
      obtain ⟨A, A', δ, e1, -, e2⟩ := matrix_exists_lem_154 (matrix_linear_eq_lem_5762 (connectedComponentIn_subset _ _ coreArithmeticDef_426.1)) matrix_linear_le_lem_2088
      have matrix_linear_eq_lem_9940 := mul_eq_one_comm.1 e1
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show Complex.ofRealHom.mapMatrix A' *ᵥ x ≠ 0 from fun e => x0 (by
        rw [← one_mulVec x, ← map_one Complex.ofRealHom.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, e, mulVec_zero]))
      have matrix_linear_eq_lem_662 := congrArg (fun x => (Complex.ofRealHom.mapMatrix A' *ᵥ x) i) hx
      simp only [show T.map (Int.castRingHom ℂ) = Complex.ofRealHom.mapMatrix (card_iff_lem_18 T) from
        Matrix.ext fun i j => (Complex.ofReal_intCast _).symm] at matrix_linear_eq_lem_662
      rw [mulVec_mulVec, ← map_mul, e2, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_9940, one_mul, map_mul, ← mulVec_mulVec, mulVec_smul,
        RingHom.mapMatrix_apply _ (diagonal δ), diagonal_map (map_zero _), mulVec_diagonal] at matrix_linear_eq_lem_662
      rw [← mul_right_cancel₀ hi matrix_linear_eq_lem_662, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs, pow_add]
      refine (matrix_linear_lt_lem_352 _ (A *ᵥ Pi.single i 1) (fun e => ?_) ?_).trans (mul_le_mul ?_ (by gcongr; linarith) (by positivity)
        (by positivity))
      · simpa [mulVec_mulVec, matrix_linear_eq_lem_9940, -mulVec_single] using congrArg (A' *ᵥ ·) e
      · rw [e2, mulVec_mulVec, mul_assoc, matrix_linear_eq_lem_9940, mul_one, ← mulVec_mulVec, ← mulVec_smul, diagonal_mulVec_single,
          ← Pi.single_smul, smul_eq_mul]
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact (by exact_mod_cast Nat.lt_two_pow_self.le : _ ≤ (2 : ℝ) ^ d.natAbs).trans (by gcongr)
  have matrix_linear_eq_lem_12402 : ∀ k c, card_iff_lem_18 T ^ k *ᵥ c = 0 → p *ᵥ c = 0 := fun k => by
    induction k with
    | zero => exact fun c e => by rw [← one_mulVec c, ← pow_zero (card_iff_lem_18 T), e, mulVec_zero]
    | succ k ih => exact fun c e => t2 c (by rw [← t1, ← mulVec_mulVec, ih _ (by rw [mulVec_mulVec, ← pow_succ, e])])
  refine ⟨N', (Nat.cast_le (α := ℝ)).1 (n1.trans ?_), n0, fun a => ⟨(T * S) *ᵥ a, matrix_linear_iff_lem_854.1 ?_, fun x m => ?_⟩⟩
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_two, pow_mul, pow_succ' _ (d.natAbs + 2)]
    gcongr
  · rw [matrix_eq_lem_1324, map_mul, ← t1, mul_assoc, ← mulVec_mulVec]
    exact P.mem _
  · have e := P.matrix_linear_eq_lem_5210 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (((N' : ℤ) • (1 : CoreArithmeticNs1920 D.n ℤ) - T * S) *ᵥ a))) _ (submodule_iff_lem_144 m)
    rw [matrix_linear_eq_lem_12402 k _ (by rw [matrix_eq_lem_1324, mulVec_mulVec, ← map_pow, ← map_mul, polynomial_rings_not_lem_24, map_zero, zero_mulVec]), zero_dotProduct, one_mul,
      WittSubspaceNs26.matrix_linear_mem_lem_958, sub_mulVec, smul_mulVec, one_mulVec] at e
    exact (congrArg (· ⬝ᵥ _) (funext fun i => by simp [submoduleDef_248])).trans (Rat.cast_eq_zero.1 e.symm)

end PureShimura.H.CombinatoricsGraphNs296
