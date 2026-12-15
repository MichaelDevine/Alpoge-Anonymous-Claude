import Proofs.MatrixLinear.CoreArithmeticNs3740CardIff18
import Proofs.MatrixLinear.CoreArithmeticNs3368MatrixLinearEqPart2
import Proofs.MatrixLinear.MatrixLinearNs126SumMem
import Proofs.MatrixLinear.PContEq186
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.CoreArithmetic.LCoreArithmeticIffPart2
import Proofs.CoreArithmetic.LCoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3368
open Matrix Complex Finset PureShimura.L
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 derivDef_10 rho ArtinGaloisStruct496 CoreArithmeticNs938)
open CombinatoricsGraphNs1064 (tensorKronecker)
open NormedSpace (exp)

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y b : IsPolynomialRingsEqPred490 n ℝ} {N : Seminorm ℝ (IsPolynomialRingsEqPred490 n ℝ)}
variable (L) in
structure MatrixLinearNs1586 (y : IsPolynomialRingsEqPred490 n ℝ) (N : Seminorm ℝ (IsPolynomialRingsEqPred490 n ℝ)) : Prop where
  sq : ∀ v, N v ^ 2 = v ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v
  cs : ∀ u v, |u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v| ≤ N u * N v
  z : ∀ v, N v ≤ 0 → v = 0
  matrix_linear_le_of_matrix_lem_2 : ∀ v w, N (ad L ℝ v *ᵥ w) ≤ N v * N w
  kl : ∀ u v, |u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v| ≤ N u * N v
  J : ∀ w, N (ad L ℝ y *ᵥ w) ≤ N w
  pp : ∀ v, MatrixLinearNs2128 L y v → N (ad L ℝ v *ᵥ y) = N v ∧ N v ^ 2 = v ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v
  top : ∀ v, (∀ w, N (ad L ℝ v *ᵥ w) ≤ N w) → N v ^ 2 ≤ n
  det_eq_lem_278 : ∀ v w, MatrixLinearNs2128 L y v → MatrixLinearNs2128 L y w → 2 * N (ad L ℝ v *ᵥ w) ^ 2 ≤ N v ^ 2 * N w ^ 2
theorem ideal_eq_lem_78 (u v : IsPolynomialRingsEqPred490 n ℝ) : u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v = -(u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ v) := by
  rw [mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec, matrixMatrixDef_250]
theorem core_arithmetic_le_lem_4928 {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (z : 0 ≤ b := by positivity) : a ≤ b := (abs_le_of_sq_le_sq' h z).2
theorem core_arithmetic_exists_lem_622 (h : y ∈ matrix_linear_nonempty_lem_12 L) (v : IsPolynomialRingsEqPred490 n ℝ) : (ad L ℝ v)ᵀ * matrixMatrixDef_250 L y = matrixMatrixDef_250 L y * ad L ℝ (-(matrixDef_210 L y *ᵥ v)) := by
  rw [matrixMatrixDef_250, mul_neg, ← mul_assoc, matrix_linear_eq_lem_290, matrix_linear_eq_lem_11984, neg_mul, neg_neg, neg_mul_neg, mul_assoc, mul_assoc, matrix_linear_eq_lem_8440 h.1, coeff_abs_eq_zero_lem h]
theorem core_arithmetic_exists_lem_162 (h : y ∈ matrix_linear_nonempty_lem_12 L) : ∃ N, MatrixLinearNs1586 L y N := by
  obtain ⟨N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := polynomial_rings_exists_lem_118 (matrix_linear_eq_lem_5762 h)
  have kl : ∀ u v, |u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v| ≤ N u * N v := fun u v => by
    have := polynomial_rings_not_lem_24 u (matrixDef_210 L y *ᵥ v)
    rwa [ideal_eq_lem_78, coeff_abs_eq_zero_lem h, abs_neg, (pow_left_inj₀ (apply_nonneg N (matrixDef_210 L y *ᵥ v)) (apply_nonneg N v) two_ne_zero).1 (by
      rw [n1, n1, ideal_eq_lem_78, ideal_eq_lem_78, coeff_abs_eq_zero_lem h, matrix_linear_eq_lem_2948])] at this
  have j : ∀ w, N (ad L ℝ y *ᵥ w) ^ 2 = -(w ⬝ᵥ matrixMatrixDef_250 L y *ᵥ ad L ℝ y *ᵥ ad L ℝ y *ᵥ w) := fun w => by
    rw [n1, matrix_linear_eventually_lem_2 (core_arithmetic_exists_lem_622 h y), matrix_eq_lem_2460, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg, dotProduct_neg]
  have core_arithmetic_ne_zero_lem_632 : ∀ v, MatrixLinearNs2128 L y v → N v ^ 2 = v ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ v := fun v p => by rw [n1, ideal_eq_lem_78, p, mulVec_neg, dotProduct_neg, neg_neg]
  refine ⟨N, n1, polynomial_rings_not_lem_24, fun v l => by_contra fun o => ?_, fun v w => core_arithmetic_le_lem_4928 ?_, kl, fun w => core_arithmetic_le_lem_4928 ?_, fun v p => ⟨?_, core_arithmetic_ne_zero_lem_632 v p⟩,
    fun v l => ?_, fun v w p q => ?_⟩
  · have : 0 < v ⬝ᵥ _ := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos o
    rw [← n1, le_antisymm l (apply_nonneg N v)] at this
    simp at this
  · have := (convexMeasureDef_106 _ _ (core_arithmetic_exists_lem_622 h (-(matrixDef_210 L y *ᵥ v)))).1 w
    rwa [mulVec_neg, coeff_abs_eq_zero_lem h, neg_neg, ← matrix_linear_eq_lem_12614, mulVec_neg, dotProduct_neg, ← ideal_eq_lem_78, ← n1, ← mul_pow] at this
  · have a := ideal_eq_lem_78 (L := L) (y := y) w (matrixDef_210 L y *ᵥ w)
    rw [coeff_abs_eq_zero_lem h, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← n1] at a
    linarith [j w, (abs_le.1 (kl w w)).2]
  · refine (pow_left_inj₀ (apply_nonneg N _) (apply_nonneg N v) two_ne_zero).1 ?_
    rw [matrix_eq_lem_1910, map_neg_eq_map, j, matrix_linear_iff_lem_1210.1 p, mulVec_neg, dotProduct_neg, neg_neg, n1]
  · have := (convexMeasureDef_106 _ _ (core_arithmetic_exists_lem_622 h v)).2 l
    rwa [← matrix_linear_eq_lem_12614, matrix_linear_eq_lem_2948, mulVec_neg, dotProduct_neg, ← ideal_eq_lem_78, ← n1] at this
  · have a := p.norm_sum_le_lem h
    have t := matrix_linear_eq_lem_4560 h.1
    have := (convexMeasureDef_106 ((1 - matrixDef_210 L y) * ad L ℝ v) (ad L ℝ v * (1 - matrixDef_210 L y)) (by
      rw [transpose_mul, ← mul_assoc (matrixMatrixDef_250 L y), ← p.sym h, transpose_sub, transpose_one, matrixMatrixDef_250]
      linear_combination (norm := noncomm_ring) (ad L ℝ v)ᵀ * matrix_linear_eq_lem_3284 h * matrixDef_210 L y)).1 w
    rw [show ad L ℝ v * (1 - matrixDef_210 L y) * ((1 - matrixDef_210 L y) * ad L ℝ v) = ad L ℝ v * ad L ℝ v + ad L ℝ v * ad L ℝ v +
      (ad L ℝ v * (ad L ℝ v * matrixDef_210 L y) - ad L ℝ v * matrixDef_210 L y * ad L ℝ v) by
        linear_combination (norm := noncomm_ring) ad L ℝ v * t * ad L ℝ v - ad L ℝ v * a, trace_add, trace_add, trace_sub,
      trace_mul_comm _ (_ * matrixDef_210 L y), ← matrix_linear_eq_lem_12614, ← core_arithmetic_ne_zero_lem_632 v p, ← mulVec_mulVec, sub_mulVec, one_mulVec, q, sub_neg_eq_add, ← two_smul ℝ,
      mulVec_smul, map_smul_eq_mul, Real.norm_two] at this
    linarith
theorem MatrixLinearNs1586.val_mem_lem (m : MatrixLinearNs1586 L y N) (x v : IsPolynomialRingsEqPred490 n ℝ) : v ⬝ᵥ matrixMatrixDef_250 L x *ᵥ v ≤ (1 + N (x - y)) ^ 4 * N v ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by simp⟩
  have e : matrixDef_210 L (y + d) *ᵥ v = matrixDef_210 L y *ᵥ v + (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ d *ᵥ v + ad L ℝ d *ᵥ ad L ℝ y *ᵥ v +
      ad L ℝ d *ᵥ ad L ℝ d *ᵥ v) := by
    simp only [matrixDef_210, matrix_linear_eq_lem_7480, pow_two, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]; module
  have d0 := apply_nonneg N d
  have v0 := apply_nonneg N v
  have a := (neg_le_abs _).trans ((m.kl v _).trans (mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans (add_le_add
    ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (m.matrix_linear_le_of_matrix_lem_2 d v)) ((m.matrix_linear_le_of_matrix_lem_2 d _).trans (mul_le_mul_of_nonneg_left (m.J v) d0))))
    ((m.matrix_linear_le_of_matrix_lem_2 d _).trans (mul_le_mul_of_nonneg_left (m.matrix_linear_le_of_matrix_lem_2 d v) d0)))) v0))
  rw [add_sub_cancel_left, ideal_eq_lem_78, e, mulVec_add, dotProduct_add, neg_add, ← ideal_eq_lem_78, ← m.sq, mulVec_smul, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_nonneg (sq_nonneg (N v * N d)) (show 0 ≤ 4 + 4 * N d + N d ^ 2 by positivity)]
theorem core_arithmetic_eq_lem_20642 (k : b ∈ matrixLinearDef_486 L y) : absDef_232 L y b - y - ad L ℝ b *ᵥ (absDef_232 L y b - y) = (2 : ℝ) • ad L ℝ b *ᵥ y := by
  have := (cont_iff_lem (z := y) k).1 rfl
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
  rw [mulVec_sub]; linear_combination (norm := module) this
theorem MatrixLinearNs1586.IsMvpolyPolyMvpolyLePred2 (m : MatrixLinearNs1586 L y N) (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : MatrixLinearNs2128 L y b) :
    ‖star (Lie.IsMvpolyPolyMvpolyLePred2 L y b) ⬝ᵥ (matrixMatrixDef_250 L y).map ofReal *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 L y b‖ = 2 * N b ^ 2 := by
  have e : ∀ u v, star (mvpoly_poly_eq_lem_10 u) ⬝ᵥ (matrixMatrixDef_250 L y).map ofReal *ᵥ mvpoly_poly_eq_lem_10 v = (u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v : ℝ) := fun u v => by
    rw [← matrix_linear_eq_of_matrix_lem_1158]; simp [mvpoly_poly_eq_lem_10, dotProduct]
  have s : ∀ u v, u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v = v ⬝ᵥ matrixMatrixDef_250 L y *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, show (matrixMatrixDef_250 L y)ᵀ = _ from (matrix_linear_eq_lem_5762 h).1]
  have j : N (ad L ℝ y *ᵥ b) = N b := by rw [matrix_eq_lem_1910, map_neg_eq_map, (m.pp b p).1]
  refine (congrArg norm ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp only [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, e, s b (_ *ᵥ b), ← m.sq, j, smul_eq_mul, star_def, conj_I]
  push_cast
  linear_combination -(N b : ℂ) ^ 2 * I_mul_I
theorem MatrixLinearNs1586.matrix_linear_exists_lem (m : MatrixLinearNs1586 L y N) (h : y ∈ matrix_linear_nonempty_lem_12 L) (k : b ∈ matrixLinearDef_486 L y) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.ArtinGaloisNs1316 L y b t c)
    (l : ∀ a, 1 - t a ^ 2 ≠ 0) : (∀ a, 2 ≤ N (c a) ^ 2) ∧ ∑ a, N (c a) ^ 2 ≤ n ∧ N (absDef_232 L y b - y) ^ 2 =
      ∑ a, 4 * (t a ^ 2 / (1 - t a ^ 2)) * (1 + 2 * (t a ^ 2 / (1 - t a ^ 2))) * N (c a) ^ 2 ∧
      (absDef_232 L y b - y) ⬝ᵥ matrixMatrixDef_250 L y *ᵥ y = ∑ a, 2 * (t a ^ 2 / (1 - t a ^ 2)) * N (c a) ^ 2 := by
  have p : ∀ a, MatrixLinearNs2128 L y (c a) := fun a => core_arithmetic_iff_lem_818.1 (f.pos a).2.2.1
  obtain ⟨u, hu⟩ : ∃ u : Fin s → IsPolynomialRingsEqPred490 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ y = u a := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin s → IsPolynomialRingsEqPred490 n ℝ, ∀ a, ad L ℝ (c a) *ᵥ u a = w a := ⟨_, fun _ => rfl⟩
  have h3 : ∀ a, ad L ℝ (c a) *ᵥ w a = u a := fun a => by
    rw [← hw, ← hu, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f.pos a).2.2.2]
  have o : ∀ a a', a' ≠ a → ad L ℝ (c a') *ᵥ u a = 0 ∧ ad L ℝ (c a') *ᵥ w a = 0 := fun a a' d => by
    have : ad L ℝ (c a') *ᵥ u a = 0 := hu a ▸ (f.matrix_linear_eq_lem_5210 _ _ d).2
    exact ⟨this, by rw [← hw, matrix_linear_eq_lem_128, this, show ad L ℝ (c a') *ᵥ c a = 0 from (f.matrix_linear_eq_lem_5210 _ _ d).1]; simp [sum_eq_zero_lem_176]⟩
  have A : ∀ v, ad L ℝ b *ᵥ v = ∑ a, t a • ad L ℝ (c a) *ᵥ v := fun v => by
    simp only [f.sum, sum_mem_lem_2116, sum_mulVec, matrix_linear_eq_zero_lem_1314, smul_mulVec]
  have LinearRecurrenceNs94 : ∀ a, ad L ℝ b *ᵥ u a = t a • w a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).1, smul_zero]) (by simp), hw]
  have submoduleAbsDef_12 : ∀ a, ad L ℝ b *ᵥ w a = t a • u a := fun a => by
    rw [A, sum_eq_single a (fun a' _ d => by rw [(o _ _ d).2, smul_zero]) (by simp), h3]
  have nu : ∀ a, u a ⬝ᵥ matrixMatrixDef_250 L y *ᵥ u a = N (c a) ^ 2 := fun a => by rw [← m.sq, ← hu, (m.pp _ (p a)).1]
  have IsMvpolyPolyLtPred22 : ∀ a v, w a ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v = u a ⬝ᵥ matrixMatrixDef_250 L y *ᵥ ad L ℝ (c a) *ᵥ v := fun a v => by rw [← hw, matrix_linear_eventually_lem_2 ((p a).sym h)]
  have uy : ∀ a, u a ⬝ᵥ matrixMatrixDef_250 L y *ᵥ y = 0 := fun a => by
    have := matrix_eq_lem_1636 (L := L) (c a) y y
    rw [hu, matrix_linear_eq_lem_2948 y] at this
    rw [ideal_eq_lem_78, matrix_eq_lem_2460]; linarith
  have wittSubspaceDef_1018 : ∀ a, w a ⬝ᵥ matrixMatrixDef_250 L y *ᵥ y = N (c a) ^ 2 := fun a => by rw [IsMvpolyPolyLtPred22, hu, nu]
  have d : absDef_232 L y b - y = ∑ a, (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) := sub_eq_of_eq_add' ((cont_iff_lem k).2 (by
    have : ∀ a, (1 - ad L ℝ b) *ᵥ (2 * t a / (1 - t a ^ 2)) • (u a + t a • w a) = (2 : ℝ) • t a • u a := fun a => by
      have := l a
      rw [mulVec_smul, sub_mulVec, one_mulVec, mulVec_add, mulVec_smul, LinearRecurrenceNs94, submoduleAbsDef_12]
      match_scalars <;> field_simp <;> ring
    simp only [mulVec_add (1 - _) y, mulVec_sum, this, ← smul_sum]
    simp only [← hu, ← A, sub_mulVec, add_mulVec]; module)).symm
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have := m.det_eq_lem_278 _ (u a) (p a) (by rw [← hu, matrix_eq_lem_1910, ← mulVec_neg]; exact matrix_linear_eq_lem_5566 h _)
    rw [hw, m.sq (w a), IsMvpolyPolyLtPred22, h3, m.sq (u a), nu] at this
    exact le_of_mul_le_mul_right this (pow_pos (lt_of_not_ge fun z => (f.pos a).2.1 (m.z _ z)) 2)
  · have e : N (∑ a, w a) ^ 2 = ∑ a, N (c a) ^ 2 := by
      rw [m.sq, sum_dotProduct]
      exact sum_congr rfl fun a _ => by rw [IsMvpolyPolyLtPred22, mulVec_sum (ad _ _ _), sum_eq_single a (fun a' _ d => (o _ _ d.symm).2) (by simp), h3, nu]
    have := (le_abs_self _).trans (m.cs (∑ a, w a) y)
    simp only [sum_dotProduct, wittSubspaceDef_1018] at this
    nlinarith [m.top y m.J, sq_nonneg (N (∑ a, w a) - N y)]
  · rw [m.sq]
    nth_rw 1 [d]
    rw [sum_dotProduct]
    refine sum_congr rfl fun a _ => ?_
    have e := congrArg (((1 + t a ^ 2) • u a + (2 * t a) • w a) ⬝ᵥ matrixMatrixDef_250 L y *ᵥ ·) (core_arithmetic_eq_lem_20642 k)
    generalize absDef_232 L y b - y = d at e ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, ← matrix_linear_eventually_lem_2 (k.1.sym h), mulVec_add, LinearRecurrenceNs94, submoduleAbsDef_12, add_dotProduct,
      smul_dotProduct, uy, wittSubspaceDef_1018, smul_eq_mul] at e ⊢
    have := l a
    field_simp
    linear_combination 2 * t a * e
  · simp only [d, sum_dotProduct, smul_dotProduct, add_dotProduct, uy, wittSubspaceDef_1018, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
end

variable {D : PolynomialRingsNs280} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
open CombinatoricsGraphNs1064.P in
theorem convexMeasureDef_320 {b : IsPolynomialRingsEqPred490 D.n ℝ} (h : b ∈ Lie.core_arithmetic_mem_lem_4 D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c} (f : Lie.ArtinGaloisNs1316 D.L D.y₀ b t c)
    (q : ∀ i, 0 < 1 - t i ^ 2) : CombinatoricsGraphNs1064.matrixMatrixDef_4 D (absDef_232 D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := matrixDef_10 (D := D)
  have e := core_arithmetic_eq_lem_22986 _ D.L _ D.mem b h s t c f B hB
  have a := det_eq_lem_358 hB (matrix_linear_le_lem_12 D (Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b)) * Lie.matrixDef_140 D.L (Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ b))
  rw [Matrix.mul_assoc (matrix_linear_le_lem_12 _ _), ← Matrix.mul_assoc _ (matrix_linear_le_lem_12 _ _), Matrix.mul_assoc _ _ (matrix_linear_le_lem_12 _ _),
    show ∀ M, matrix_linear_mem_lem_2370 D.L ℂ * matrix_linear_le_lem_12 D M = Mᴴ * matrix_linear_mem_lem_2370 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ det_eq_lem_170,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [core_arithmetic_eq_lem_4392, E, matrix_linear_eq_lem_3852 D.mem ((matrix_linear_eq_lem_2424 D.mem).le h)]
  refine (congrArg norm (mul_right_cancel₀ (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem core_arithmetic_exists_lem_338 (hx : x ∈ D.X) (hy : y ∈ D.X) : ∃ b ∈ matrixLinearDef_486 D.L y, absDef_232 D.L y b = x := (closed_eq_lem_2 (matrix_linear_mem_lem_2604 hy)).1.le ((matrix_linear_iff_lem_1008 hy).ge hx)
theorem core_arithmetic_le_lem_6802 (hx : x ∈ D.X) (hy : y ∈ D.X) {c : ℕ} (hc : 8 * D.n < c) : (0 < rho D x y ∧ rho D x y * (1 + derivDef_10 D y x / c) ≤ 1 ∧
    1 ≤ rho D x y * (1 + derivDef_10 D y x) ^ c) ∧ derivDef_10 D y x ≤ 2 * ((x - y) ⬝ᵥ matrixMatrixDef_250 D.L y *ᵥ y) + ((x - y) ⬝ᵥ matrixMatrixDef_250 D.L y *ᵥ y) ^ 2 ∧
      0 ≤ (x - y) ⬝ᵥ matrixMatrixDef_250 D.L y *ᵥ y := by
  obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hx hy
  have h := matrix_linear_mem_lem_2604 hy
  have k' := (matrix_linear_eq_lem_2424 h).ge k
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  obtain ⟨s, t, e, f, ht, -⟩ := core_arithmetic_eq_lem_10876 _ D.L _ h b k'.1
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 k' i) two_ne_zero)
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := m.matrix_linear_exists_lem h k f fun a => (q a).ne'
  have r : rho D (absDef_232 D.L y b) y = ∏ a, (1 - t a ^ 2) ^ N (e a) ^ 2 := by
    have a := CombinatoricsGraphNs1064.P.card_eq_lem_12 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy hx
    rw [rho, mul_comm, ← a, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (a.trans_ne (mul_pos (CombinatoricsGraphNs1064.P.norm_lt_lem_84 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hy)
      (CombinatoricsGraphNs1064.P.norm_lt_lem_84 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hx)).ne'))]
    exact (convexMeasureDef_320 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) k' f q).trans (prod_congr rfl fun a _ => by rw [(m.pp _ (core_arithmetic_iff_lem_818.1 (f.pos a).2.2.1)).2])
  have := combinatoricsGraphDef_88 (c := c) (fun a => ⟨q a, div_nonneg (sq_nonneg _) (q a).le, by have := (q a).ne'; field_simp; ring, f1 a⟩)
    (by have : (8 * D.n : ℝ) < c := by exact_mod_cast hc
        linarith) ((m.sq _).symm.trans linear_recurrence_eq_lem_228)
  rw [r, linear_recurrence_eq_lem_836]
  exact ⟨this.1, this.2, sum_nonneg fun a _ => by have := q a; positivity⟩

theorem MatrixLinearNs1586.IsMvpolyPolyCardExistsPred10 {N} (m : MatrixLinearNs1586 D.L y N) (h : y ∈ matrix_linear_nonempty_lem_12 D.L) {b} (k : b ∈ matrixLinearDef_486 D.L y) : N b ^ 2 ≤ D.n ∧ N b ≤ N (absDef_232 D.L y b - y) := by
  have A : ∀ w, N (ad D.L ℝ b *ᵥ w) ≤ N w := fun w => core_arithmetic_le_lem_4928 (by
    have : 0 ≤ w ⬝ᵥ (matrixMatrixDef_250 D.L y * (1 - ad D.L ℝ b ^ 2)) *ᵥ w := ((matrix_linear_eq_lem_2424 h).ge k).2.posSemidef.dotProduct_mulVec_nonneg w
    rwa [← mulVec_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, dotProduct_sub, ← matrix_linear_eventually_lem_2 (k.1.sym h), ← m.sq,
      ← m.sq, sub_nonneg] at this)
  have B := (map_sub_le_add N (absDef_232 D.L y b - y) _).trans (add_le_add le_rfl (A (absDef_232 D.L y b - y)))
  rw [core_arithmetic_eq_lem_20642 k, map_smul_eq_mul, Real.norm_two, (m.pp b k.1).1] at B
  exact ⟨m.top b A, by linarith⟩

theorem abelian_heights_le_lem_14 (combinatoricsGraphDef_234 : ArtinGaloisStruct496) : CoreArithmeticNs938 := fun n => ⟨8 * n + 4, by omega, fun D hn x hx y hy => by
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := core_arithmetic_le_lem_6802 hx hy (c := 8 * n + 4) (by omega)
  have h := matrix_linear_mem_lem_2604 hy
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  obtain ⟨N', m'⟩ := core_arithmetic_exists_lem_162 (matrix_linear_mem_lem_2604 hx)
  have e : ∀ v, euclid_norm_eq_lem_8 D y v = N v ^ 2 := fun v => (m.sq v).symm
  have e' : ∀ v, euclid_norm_eq_lem_8 D x v = N' v ^ 2 := fun v => (m'.sq v).symm
  have l : (D.n : ℝ) ≤ n := Nat.cast_le.2 hn
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have t := (m.top y m.J).trans l
  refine ⟨a1, a2, a3, fun v => (m.val_mem_lem x v).trans ?_, fun T p MatrixLinearNs2180 => ?_, ?_, by rw [e]; push_cast; linarith, fun v w => ?_⟩
  · rw [derivDef_10, e, e, Real.sqrt_sq (apply_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right (apply_nonneg _ _)) (by omega)) (sq_nonneg _)
  · have := p y
    rw [e, e'] at this
    rw [((combinatoricsGraphDef_234 D y hy).2.2.1 x hx).2.2.1, derivDef_10, e']
    push_cast
    nlinarith [(m'.top x m'.J).trans l, pow_le_pow_left₀ (apply_nonneg _ _) (map_sub_le_add N' y x) 2, sq_nonneg (N' y - N' x),
      mul_le_mul_of_nonneg_left t MatrixLinearNs2180, mul_nonneg n0 MatrixLinearNs2180]
  · obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hx hy
    obtain ⟨A, B⟩ := m.IsMvpolyPolyCardExistsPred10 h k
    rw [matrix_linear_eq_lem_3852 h k, mul_min_of_nonneg _ _ (Nat.cast_nonneg _), derivDef_10, e]
    refine (m.IsMvpolyPolyMvpolyLePred2 h k.1).trans_le (le_min (by push_cast; linarith) (mul_le_mul (by push_cast; linarith)
      (pow_le_pow_left₀ (apply_nonneg _ _) B 2) (sq_nonneg _) (Nat.cast_nonneg _)))
  · rw [e, e, e, ← mul_pow, ← sq_abs (v ⬝ᵥ _)]
    exact ⟨pow_le_pow_left₀ (apply_nonneg _ _) (m.matrix_linear_le_of_matrix_lem_2 v w) 2, pow_le_pow_left₀ (abs_nonneg _) (m.kl v w) 2⟩⟩

theorem polynomial_rings_eq_lem_776 : CoreArithmeticNs3740.MvpolyPolyCoeffStruct26 := fun _ => ⟨400, by norm_num, fun D _ x hx v core_arithmetic_eq_lem_15176 => by
  have h := matrix_linear_mem_lem_2604 hx
  obtain ⟨N, m⟩ := core_arithmetic_exists_lem_162 h
  have e : ∀ v, derivDef_10 D x v = N (v - x) ^ 2 := fun v => (m.sq _).symm
  have val_fld_3528 := apply_nonneg N (v - x)
  have η : N (v - x) ≤ 1 / 20 := core_arithmetic_le_lem_4928 (by rw [e] at core_arithmetic_eq_lem_15176; push_cast at core_arithmetic_eq_lem_15176; linarith)
  have H : ∀ z ∈ D.X, -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) → N (z - x) ≤ 3 * N (v - x) := fun z hz l => by
    obtain ⟨-, a, b⟩ := core_arithmetic_le_lem_6802 hz hx (Nat.lt_succ_self _)
    have c : (z - x) ⬝ᵥ matrixMatrixDef_250 D.L x *ᵥ x ≤ N (z - x) * N (v - x) := le_trans (by
      rw [ideal_eq_lem_78, matrix_eq_lem_2460, mulVec_sub, dotProduct_sub, sub_dotProduct z x (_ *ᵥ v)]; linarith) (abs_le.1 (m.kl (z - x) (v - x))).2
    have d := apply_nonneg N (z - x)
    rw [e] at a
    have := pow_le_pow_left₀ b (c.trans (mul_le_mul_of_nonneg_left η d)) 2
    by_contra o
    nlinarith
  have cf : Continuous fun z => -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) := (continuous_id.dotProduct continuous_const).neg
  obtain ⟨y, ⟨hy, core_arithmetic_le_lem_1694⟩, mvpolyPolySumDef_62⟩ := (matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h) ((1 + N x) ^ 2) (S := {z ∈ D.X | -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) ≤ -(x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)})
    ((closed_eq_lem_2 D.mem).2.inter (isClosed_le cf continuous_const)) fun z hz => (m.sq z).ge.trans (pow_le_pow_left₀ (apply_nonneg _ _) (by
      have := map_add_le_add N (z - x) x
      rw [sub_add_cancel] at this
      linarith [H z hz.1 hz.2]) 2)).exists_isMinOn ⟨x, hx, le_rfl⟩ cf.continuousOn
  have h' := matrix_linear_mem_lem_2604 hy
  have y2 := H y hy core_arithmetic_le_lem_1694
  have h_val_hyp_172 : ad D.L ℝ y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 h) (dotProduct_eq_zero _ fun w => by
    have : -((ad D.L ℝ w * 1 + 1 * 0) *ᵥ y ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v) = 0 := MatrixLinearNs126.matrix_linear_le_lem_170 (ad D.L ℝ w) 0 1
      ⟨⟨fun M => -(M *ᵥ y ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v), fun A B => by rw [add_mulVec, add_dotProduct, neg_add]⟩, fun r A => by
        simp only [smul_mulVec, smul_dotProduct, smul_neg, RingHom.id_apply]⟩ fun s => by
      rw [smul_zero, NormedSpace.exp_zero, mul_one, mul_one, ← matrix_linear_eq_zero_lem_1314]
      refine (congrArg (fun z => -(z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)) (one_mulVec y)).trans_le ?_
      exact (le_total _ _).elim (fun o => mvpolyPolySumDef_62 ⟨cont_mem_lem_18 _ hy, o⟩) core_arithmetic_le_lem_1694.trans
    rwa [mul_one, mul_zero, add_zero, matrix_eq_lem_1910, neg_dotProduct, neg_neg, matrix_eq_lem_1636, neg_eq_zero, dotProduct_comm] at this)
  have IsWittSubspaceLtPred50 : ad D.L ℝ v *ᵥ y = 0 := by rw [matrix_eq_lem_1910, h_val_hyp_172, neg_zero]
  obtain ⟨N', m'⟩ := core_arithmetic_exists_lem_162 h'
  have h_eventually_hyp_96 : N' (y - v) ≤ 1 / 2 := core_arithmetic_le_lem_4928 (by
    have := map_sub_le_add N (y - x) (v - x)
    rw [sub_sub_sub_cancel_right] at this
    refine (m'.sq _).trans_le ((m.val_mem_lem y _).trans (le_trans (b := (1 + 1 / 5) ^ 4 * (1 / 5) ^ 2) ?_ (by norm_num)))
    gcongr <;> linarith)
  have h_eq_hyp_5448 : ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ y *ᵥ w = 0 := fun w z => m'.z _ (by
    have a := m'.matrix_linear_le_of_matrix_lem_2 (y - v) (ad D.L ℝ y *ᵥ w)
    rw [matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_eq_lem_128 v, IsWittSubspaceLtPred50, z, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero, sub_zero, matrix_eq_lem_1910, map_neg_eq_map,
      (m'.pp _ (matrix_linear_eq_lem_5566 h' w)).1] at a
    nlinarith [apply_nonneg N' (ad D.L ℝ y *ᵥ w)])
  refine ⟨y, hy, by rw [e, e]; push_cast; nlinarith [apply_nonneg N (y - x)], fun z hz => ⟨fun o => ?_, fun o => o ▸ IsWittSubspaceLtPred50⟩, h_eq_hyp_5448⟩
  obtain ⟨b, k, rfl⟩ := core_arithmetic_exists_lem_338 hz hy
  have t : matrixDef_210 D.L y *ᵥ (absDef_232 D.L y b - y) = absDef_232 D.L y b - y := by
    rw [mulVec_sub, matrix_eq_lem_2460, matrixDef_210, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h_eq_hyp_5448 _ o, mulVec_zero, smul_zero, add_zero,
      one_mulVec]
  have a := congrArg (matrixDef_210 D.L y *ᵥ ·) (core_arithmetic_eq_lem_20642 k)
  simp only [mulVec_sub _ _ (_ *ᵥ _), mulVec_smul, (matrix_linear_eq_lem_8440 h'.1).matrix_linear_le_of_matrix_lem_2, t, show matrixDef_210 D.L y *ᵥ b = -b from k.1, matrix_eq_lem_2460, matrix_linear_eq_lem_11984,
    neg_mulVec] at a
  linear_combination (norm := module) (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • core_arithmetic_eq_lem_20642 k⟩
end PureShimura.CoreArithmeticNs3368
