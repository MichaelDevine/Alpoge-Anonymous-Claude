import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace ArtinGaloisNs678
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def matrix_linear_eq_lem_10708 (M : CoreArithmeticNs1920 n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem sum_eq_lem_840 (x y : Fin n → R) : matrix_linear_eq_lem_10708 1 x y = ∑ j, x j * y j := by simp [matrix_linear_eq_lem_10708, one_apply]

theorem sum_eq_lem_1402 (M : CoreArithmeticNs1920 n) (x y : Fin n → R) : matrix_linear_eq_lem_10708 M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [matrix_linear_eq_lem_10708, Finset.mul_sum, mul_smul_comm]

theorem sum_eq_lem_1780 (M : CoreArithmeticNs1920 n) (x y : Fin n → R) : matrix_linear_eq_lem_10708 M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [matrix_linear_eq_lem_10708, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem coreArithmeticDef_1216 (P Q : CoreArithmeticNs1920 n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem absDef_436 (P M Q : CoreArithmeticNs1920 n) (x y : Fin n → R) :
    matrix_linear_eq_lem_10708 M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = matrix_linear_eq_lem_10708 (Pᵀ * M * Q) x y := by
  rw [sum_eq_lem_1402]
  simp only [coreArithmeticDef_1216]
  refine ((sum_eq_lem_1780 Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (sum_eq_lem_1402 _ _ _)).trans ?_
  simp only [coreArithmeticDef_1216, sum_eq_lem_1402, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, ConvexMeasureNs1494 T (x j) c) (h' : ∀ j, ConvexMeasureNs1494 T (y j) d) (M : CoreArithmeticNs1920 n) (s : ℂ) :
    ConvexMeasureNs1494 T (s • matrix_linear_eq_lem_10708 M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [ConvexMeasureNs1494, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [matrix_linear_eq_lem_10708, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem sum_iff_lem (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem sum_eq_lem_12 {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem sum_eq_zero_lem_68 {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using sum_eq_lem_12 (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem matrix_linear_mem_lem_14 {a b a' b' : Fin n → R} (matrix_linear_eq_lem_2192 : ∀ j k, a j * a' k + a' k * a j = (1 : CoreArithmeticNs1920 n) j k • 1) (matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ j k, b j * b' k + b' k * b j = (1 : CoreArithmeticNs1920 n) j k • 1)
    (matrixLinearDef_184 : ∀ j k, b' k * a j + a j * b' k = 0) (poly_prop_of_coeff_lem_4 : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : CoreArithmeticNs1920 n} (h : g * g' = 1) :
    matrix_linear_eq_lem_10708 g a b * matrix_linear_eq_lem_10708 g' b' a' - matrix_linear_eq_lem_10708 g' b' a' * matrix_linear_eq_lem_10708 g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := absDef_436 g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, sum_eq_lem_840, sum_eq_lem_840] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : CoreArithmeticNs1920 n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine sum_eq_lem_12 (fun k => (add_comm _ _).trans ((sum_eq_lem_12 (fun m => (add_comm _ _).trans (matrix_det_ne_zero_of_lin_indep_lem_4 k m)) _).trans ?_)) _
    simp [one_apply]
  have linear_recurrence_eq_lem_486 := fun j l => sum_eq_zero_lem_68 (matrixLinearDef_184 j) fun k => g' k l
  have linear_recurrence_eq_lem_500 := fun j l => sum_eq_zero_lem_68 (fun k => poly_prop_of_coeff_lem_4 k l) (g j)
  rw [sum_eq_lem_1402, sum_eq_lem_1780]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : CoreArithmeticNs1920 n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, matrix_linear_eq_lem_2192, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := matrix_det_ne_zero_of_lin_indep_lem_4 j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem witt_subspace_exists_lem_2 {a b : Fin n → R} (matrix_linear_eq_lem_2192 : ∀ j k, a j * a k + a k * a j = 0) (matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ j k, b j * b k + b k * b j = 0)
    (matrixLinearDef_184 : ∀ j k, a j * b k + b k * a j = 0) (M : CoreArithmeticNs1920 n) : IsNilpotent (matrix_linear_eq_lem_10708 M a b) := by
  have matrix_deriv_coeff_eq_lem : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => sum_iff_lem (matrix_linear_eq_lem_2192 j l) ((add_comm _ _).trans (matrixLinearDef_184 l k))
  rw [matrix_linear_eq_lem_10708, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((matrix_deriv_coeff_eq_lem _ _ _).mul_right (sum_iff_lem (matrixLinearDef_184 _ _) (matrix_det_ne_zero_of_lin_indep_lem_4 _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, matrix_det_ne_zero_of_lin_indep_lem_4, smul_zero]
  rw [sq, ← mul_assoc, (matrix_deriv_coeff_eq_lem _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_4 (sl : TensorLiouvilleStruct42) {L Λ L' Λ' h P P' : R} (s : TensorLiouvilleStruct50 L Λ h) (s' : TensorLiouvilleStruct50 L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.prop_fld_2216, s'.prop_fld_2216, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [ConvexMeasureNs1494, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem matrix_linear_prop_lem_860 {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.IsConvexMeasureEqPred38 (x j) (y j)) {M : CoreArithmeticNs1920 n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.IsConvexMeasureEqPred38 (s • matrix_linear_eq_lem_10708 M x y) (-(s • matrix_linear_eq_lem_10708 M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.prop_fld_504 v, ← h j, G.prop_fld_504]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [matrix_linear_eq_lem_10708, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem matrix_linear_eq_zero_lem_2 (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem matrix_linear_eq_lem_6 (g : CoreArithmeticNs1920 n) : G.L g = I • matrix_linear_eq_lem_10708 g G.a G.b := rfl
theorem matrix_linear_eq_lem_10958 (g : CoreArithmeticNs1920 n) : G.Λ g = -I • matrix_linear_eq_lem_10708 g⁻¹ G.b' G.a' := by rw [ConvexMeasureNs1070.Λ, matrix_linear_eq_lem_10708, Finset.sum_comm]
theorem matrix_linear_eq_lem_13958 (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, ConvexMeasureNs1070.a', ConvexMeasureNs1070.core_arithmetic_iff_lem_206]
theorem artin_galois_le_lem_2990 (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem matrix_linear_eq_lem_2192 (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [matrix_linear_eq_lem_13958, matrix_linear_eq_lem_13958, matrix_linear_eq_zero_lem_2]
theorem poly_prop_of_coeff_lem_4 (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, matrix_linear_eq_zero_lem_2]
theorem matrix_det_ne_zero_of_lin_indep_lem_4 (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [artin_galois_le_lem_2990, artin_galois_le_lem_2990, matrix_linear_eq_zero_lem_2]
theorem matrixLinearDef_184 (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.complexAnalyticDef_42 _ _

theorem matrix_linear_eq_zero_of_det_lem (M : CoreArithmeticNs1920 n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : matrix_linear_eq_lem_10708 M x y u = 0 := by
  simp [matrix_linear_eq_lem_10708, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem sum_eq_lem_776 {A : E n →L[ℝ] E n} (l : ∀ w, A w = matrix_linear_eq_lem_128 A *ᵥ w) (g : CoreArithmeticNs1920 n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, mvpoly_poly_tot_deg_le_lem_236 j ∘L A = ∑ l, matrix_linear_eq_lem_128 A j l • mvpoly_poly_tot_deg_le_lem_236 l := fun j => ContinuousLinearMap.ext fun w => by simp [mvpoly_poly_tot_deg_le_lem_236, l w, mulVec, dotProduct]
  have f2 : ∀ j, val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j) ∘L A = ∑ l, (matrix_linear_eq_lem_128 A).map (starRingEnd ℂ) j l • val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [mvpoly_poly_tot_deg_le_lem_236, val_lt_lem_128, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, matrix_linear_eq_lem_128 A j l • G.a l) * G.Γ A := fun j => by simp only [ConvexMeasureNs1070.a, G.prop_fld_206, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (matrix_linear_eq_lem_128 A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [ConvexMeasureNs1070.b, G.prop_fld_206, f2, map_sum, map_smul]
  rw [matrix_linear_eq_lem_6, matrix_linear_eq_lem_6, pull, ← absDef_436, mul_smul_comm, smul_mul_assoc, matrix_linear_eq_lem_10708, matrix_linear_eq_lem_10708, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (deriv_sum_eq_of_coeff_lem : IsSumEqZeroPred20)
include deriv_sum_eq_of_coeff_lem

theorem matrix_linear_le_lem_378 (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : CoreArithmeticNs1920 n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : CoreArithmeticNs1920 n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (deriv_sum_eq_of_coeff_lem n V G).1
  rw [ConvexMeasureNs1070.a, ConvexMeasureNs1070.b, ConvexMeasureNs1070.a', ConvexMeasureNs1070.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [mvpoly_poly_tot_deg_le_lem_236, val_lt_lem_128]
    norm_num
  · simp [mvpoly_poly_tot_deg_le_lem_236, val_lt_lem_128, e]

theorem matrix_linear_eq_lem_952 {g : CoreArithmeticNs1920 n} (hg : g.PosDef) : TensorLiouvilleStruct50 (G.L g) (G.Λ g) G.h := by
  have abs_lt_lem_58 := (deriv_sum_eq_of_coeff_lem n V G).2.2.2.2.2.2.1
  have abelianHeightsDef_260 := wt (fun j => (abs_lt_lem_58 j).2.2.2.2.1) (fun j => (abs_lt_lem_58 j).2.2.2.2.2.1) g I
  have complexAnalyticDef_38 := wt (fun j => (abs_lt_lem_58 j).2.2.2.2.2.2.2) (fun j => (abs_lt_lem_58 j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at abelianHeightsDef_260
  rw [← neg_add, one_add_one_eq_two] at complexAnalyticDef_38
  rw [matrix_linear_eq_lem_6, matrix_linear_eq_lem_10958]
  refine ⟨?_, abelianHeightsDef_260, complexAnalyticDef_38, (witt_subspace_exists_lem_2 (matrix_det_ne_zero_of_lin_indep_lem_4 G) (matrix_linear_eq_lem_2192 G) (poly_prop_of_coeff_lem_4 G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, ConvexMeasureNs1070.h]
  exact matrix_linear_mem_lem_14 (fun j k => (matrix_linear_le_lem_378 G deriv_sum_eq_of_coeff_lem j k).1) (fun j k => (matrix_linear_le_lem_378 G deriv_sum_eq_of_coeff_lem j k).2.1) (fun j k => (add_comm _ _).trans (matrix_linear_le_lem_378 G deriv_sum_eq_of_coeff_lem j k).2.2.1)
    (fun j k => (matrix_linear_le_lem_378 G deriv_sum_eq_of_coeff_lem j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end ArtinGaloisNs678

open ArtinGaloisNs678 in
theorem matrix_linear_eq_lem_12726 : TensorLiouvilleStruct28 → TensorLiouvilleStruct42 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2 := by
  intro matrix_linear_eq_lem_3360 sl lin artinGaloisDef_1432 deriv_sum_eq_of_coeff_lem n V _ _ _ G g hg
  obtain ⟨d1, -, -, core_arithmetic_le_lem_3474, cont_eq_lem_108, polynomialRingsDef_188, abs_lt_lem_58, -, dt, -, d0, -⟩ := deriv_sum_eq_of_coeff_lem n V G
  have abelianHeightsDef_260 := wt (fun j => (abs_lt_lem_58 j).1) (fun j => (abs_lt_lem_58 j).2.1) g I
  have complexAnalyticDef_38 := wt (fun j => (abs_lt_lem_58 j).2.2.2.1) (fun j => (abs_lt_lem_58 j).2.2.1) g⁻¹ (-I)
  rw [ConvexMeasureNs1494, add_neg_cancel, zero_smul, sub_eq_zero] at abelianHeightsDef_260 complexAnalyticDef_38
  rw [← matrix_linear_eq_lem_6] at abelianHeightsDef_260
  rw [← matrix_linear_eq_lem_10958] at complexAnalyticDef_38
  refine ⟨matrix_linear_eq_lem_952 G deriv_sum_eq_of_coeff_lem hg, abelianHeightsDef_260, complexAnalyticDef_38, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [ConvexMeasureNs1070.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact sum_iff_lem (G.complexAnalyticDef_42 (mvpoly_poly_tot_deg_le_lem_236 j) ξ) (G.complexAnalyticDef_42 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 k)) ξ)
  · rw [matrix_linear_eq_lem_6]
    exact matrix_linear_prop_lem_860 G (fun j => G.polynomial_rings_eq_lem_5644 (mvpoly_poly_tot_deg_le_lem_236 j)) hg.isHermitian conj_I
  · rw [matrix_linear_eq_lem_10958]
    refine matrix_linear_prop_lem_860 G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.prop_fld_504 v, ConvexMeasureNs1070.b', ← (d1 0 _).2.2.1 v u, G.prop_fld_504, ConvexMeasureNs1070.a']
  · rw [ConvexMeasureNs1070.T, matrix_linear_eq_lem_6, matrix_linear_eq_lem_10958]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, matrix_linear_eq_zero_of_det_lem g (matrixLinearDef_184 G) fun j => (d0 j).1, matrix_linear_eq_zero_of_det_lem g⁻¹ (poly_prop_of_coeff_lem_4 G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, sqrtNormIntegralDef, -, -, -, core_arithmetic_le_lem_4034⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := artinGaloisDef_1432 n V G
  have pd := (core_arithmetic_le_lem_4034 g).2.2.2 hg a0
  have hL := sum_eq_lem_776 G sqrtNormIntegralDef g
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine polynomial_rings_eq_of_mvpoly_poly_lem_4 sl (matrix_linear_eq_lem_952 G deriv_sum_eq_of_coeff_lem hg) (matrix_linear_eq_lem_952 G deriv_sum_eq_of_coeff_lem pd) (P' := G.Γ B) (by rw [← g2, mvpoly_poly_eq_lem_1986, g1]) (by rw [← g2, polynomial_rings_eq_lem_4406, g1]) hL ?_
    rw [polynomialRingsDef_188, mul_sub, sub_mul, (core_arithmetic_le_lem_3474 A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (core_arithmetic_le_lem_4034 g).2.2.1, hL, hΛ, ((matrix_linear_eq_lem_3360 _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [ConvexMeasureNs1070.T, ConvexMeasureNs1070.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, cont_eq_lem_108, mul_smul_comm, smul_mul_assoc,
    (core_arithmetic_le_lem_3474 A (MatrixLinearNs1444 n) (MatrixLinearNs1444 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end ProjectiveVarieties.CoreArithmeticNs3214
