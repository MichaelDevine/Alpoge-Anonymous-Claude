import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs628
section
variable {A : Type} [Ring A] [Algebra ℂ A]
omit [Algebra ℂ A] in
theorem core_arithmetic_le_lem {ι : Type} [Fintype ι] {x y t : ι → A} {z : A} (h1 : ∀ k, x k * z + z * x k = 0) (h2 : ∀ k, y k * z + z * y k = t k) :
    (∑ k, x k * y k) * z - z * ∑ k, x k * y k = ∑ k, x k * t k := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← h2, ← mul_assoc z, eq_neg_of_add_eq_zero_right (h1 k)]
  noncomm_ring
theorem matrix_linear_eq_zero_lem_714 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x + β • y) * z + z * α • (x + β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem matrix_linear_eq_zero_lem_114 {x y z : A} {α β : ℂ} (h1 : x * z + z * x = 0) (h2 : y * z + z * y = 0) : α • (x - β • y) * z + z * α • (x - β • y) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  module
theorem matrix_linear_eq_lem_2540 (pl : TensorLiouvilleStruct28) {n : ℕ} {T N P Q a b : A} (hT : T = N - P - Q) (matrixLinearDef_1292 : IsTensorLiouvilleEqZeroPred2 n T) (h1 : ConvexMeasureNs1494 N a 1) (h2 : ConvexMeasureNs1494 N b 1) (p1 : P * a - a * P = 0)
    (witt_subspace_eq_lem_336 : Q * a - a * Q = b) (p2 : P * b - b * P = a) (core_arithmetic_exists_lem_182 : Q * b - b * Q = 0) : sumDef_8 n T * a = b * sumDef_8 n T ∧ sumDef_8 n T * b = a * sumDef_8 n T := by
  rw [ConvexMeasureNs1494, one_smul] at h1 h2
  have e1 := ((pl A n T).1 T (a + b) (by rw [hT]; linear_combination (norm := noncomm_ring) h1 + h2 - p1 - witt_subspace_eq_lem_336 - p2 - core_arithmetic_exists_lem_182)).2
  have e2 := (((pl A n T).2.2.1 matrixLinearDef_1292).2.2.2.2.2.2.2.1 (a - b) (by
    rw [ConvexMeasureNs1494, two_smul, hT]; linear_combination (norm := noncomm_ring) h1 - h2 - p1 - witt_subspace_eq_lem_336 + p2 + core_arithmetic_exists_lem_182)).2.2
  constructor <;> refine smul_right_injective A (two_ne_zero (α := ℂ)) ?_ <;> simp only [two_smul]
  · linear_combination (norm := noncomm_ring) e1 + e2
  · linear_combination (norm := noncomm_ring) e1 - e2
end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
section
variable {q : V →L⋆[ℂ] V →L[ℂ] ℂ} {σ : V →L[ℂ] V} (hs : ∀ u v, (q u (σ v)).re = (q v (σ u)).re) (hp : ∀ u, 0 ≤ (q u (σ u)).re)
include hs hp
theorem matrix_linear_le_lem_378 {P P' : V →L[ℂ] V} {s : ℝ} (ad : ∀ x y, q (P x) (σ y) = q x (σ (P' y))) (e : P * P' + P' * P = (s : ℂ) • 1) (x : V) :
    (q (P x) (σ (P x))).re ≤ s * (q x (σ x)).re := by
  have e0 : P (P' x) + P' (P x) = (s : ℂ) • x := congrArg (fun f : V →L[ℂ] V => f x) e
  have := hp (P' x)
  rw [← ad, hs] at this
  rw [ad, eq_sub_of_add_eq' e0, map_sub, map_sub, map_smul, map_smul, sub_re, smul_eq_mul, re_ofReal_mul]
  linarith
theorem matrix_linear_le_lem_2338 {n : ℕ} {v : Fin n → V} {B : ℝ} (h : ∀ j, (q (v j) (σ (v j))).re ≤ B) : (q (∑ j, v j) (σ (∑ j, v j))).re ≤ n ^ 2 * B := by
  have k : ∀ i j, (q (v i) (σ (v j))).re ≤ B := fun i j => by
    have := hp (v i - v j)
    simp only [map_sub, _root_.sub_apply, sub_re] at this
    linarith [h i, h j, hs (v i) (v j)]
  simp only [map_sum, _root_.sum_apply, re_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => k _ _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
end

variable {n : ℕ}
theorem ex {ξ : E n →L[ℝ] ℂ} (h : ∀ w, ξ (I • w) = -I * ξ w) (w : E n) : ξ w = ∑ k, starRingEnd ℂ (w k) * ξ (Pi.single k 1) := by
  have s : ∀ (c : ℂ) (y : E n), ξ (c • y) = starRingEnd ℂ c * ξ y := fun c y => by
    have e : c • y = c.re • y + c.im • I • y := by
      conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
      rfl
    rw [e, map_add, map_smul, map_smul, h]
    apply Complex.ext <;> simp
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e, map_sum]
  simp only [s]
theorem sum_eq_lem_26 (w : E n) : convexMeasureDef_628 1 w = ∑ k, normSq (w k) := by
  simp [convexMeasureDef_628, dotProduct, mul_conj]
theorem matrix_linear_eq_lem_6810 (X : E n →L[ℝ] E n) (j : Fin n) (w : E n) : (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) (I • w) = -I * (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) w := by
  show ((1 / 2 : ℝ) • (X (I • w) + I • X (I • I • w))) j = -I * ((1 / 2 : ℝ) • (X w + I • X (I • w))) j
  rw [smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (2⁻¹ * X (I • w) j) * I_mul_I

theorem mvpoly_poly_eq_lem [FiniteDimensional ℂ V] (pl : TensorLiouvilleStruct28) (dl : IsSumEqZeroPred20) (matrix_linear_iff_lem_120 : IsConvexMeasureNeZeroPred8) (G : ConvexMeasureNs1070 n V) (X : E n →L[ℝ] E n) (c : ℝ)
    (hX : ∀ w, convexMeasureDef_628 1 (norm_sum_le_lem X w) ≤ c ^ 2 * convexMeasureDef_628 1 w) (u : V) :
    (G.q (G.sumDef_80 X u) (G.σ 1 (G.sumDef_80 X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ 1 u)).re := by
  obtain ⟨c1, -, -, -, -, -, wt, -⟩ := dl n V G
  obtain ⟨matrixLinearDef_1292, polynomialRingsDef_692, mvpolyPolyIdealDef_138, -⟩ := matrix_linear_iff_lem_120 n V G 1 PosDef.one
  have hs : ∀ u v, (G.q u (G.σ 1 v)).re = (G.q v (G.σ 1 u)).re := fun u v => by rw [← polynomialRingsDef_692 u v, ← G.prop_fld_504 v, conj_re]
  have hp : ∀ u, 0 ≤ (G.q u (G.σ 1 u)).re := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (mvpolyPolyIdealDef_138 u h).le
  have A1 : ∀ j w, G.core_arithmetic_iff_lem_206 w * G.a j + G.a j * G.core_arithmetic_iff_lem_206 w = w j • 1 := fun j w => (add_comm _ _).trans ((c1 (mvpoly_poly_tot_deg_le_lem_236 j) w).1.trans (by
    congr 1
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-(1 / 2) * w j) * I_mul_I))
  have A2 : ∀ j w, G.a j * G.convexMeasureDef_82 w + G.convexMeasureDef_82 w * G.a j = 0 := fun j w => (c1 (mvpoly_poly_tot_deg_le_lem_236 j) w).2.1.trans (by
    rw [show 1 / 2 * (mvpoly_poly_tot_deg_le_lem_236 j w + I * mvpoly_poly_tot_deg_le_lem_236 j (I • w)) = 0 from ?_, zero_smul]
    show 1 / 2 * (w j + I * (I * w j)) = 0
    linear_combination (1 / 2 * w j) * I_mul_I)
  have MatrixLinearNs2338 : ∀ ξ : E n →L[ℝ] ℂ, (∀ w, ξ (I • w) = -I * ξ w) → ∀ w, G.e ξ * G.convexMeasureDef_82 w + G.convexMeasureDef_82 w * G.e ξ = ξ w • 1 := fun ξ h w =>
    (c1 ξ w).2.1.trans (by
      congr 1
      rw [h]
      linear_combination (-(1 / 2) * ξ w) * I_mul_I)
  have MatrixLinearNs224 : ∀ j w, G.b j * G.convexMeasureDef_82 w + G.convexMeasureDef_82 w * G.b j = starRingEnd ℂ (w j) • 1 := fun j w => MatrixLinearNs2338 (val_lt_lem_128 (mvpoly_poly_tot_deg_le_lem_236 j)) (fun w => by
    show starRingEnd ℂ (I * w j) = -I * starRingEnd ℂ (w j)
    rw [map_mul, conj_I]) w
  have i0 : ∀ Y w, G.i Y * G.convexMeasureDef_82 w + G.convexMeasureDef_82 w * G.i Y = 0 := fun Y w => (add_comm _ _).trans (matrix_linear_eq_zero_lem_714 (G.ii _ _) (G.ii _ _))
  have hT : G.T 1 = G.N - ∑ k, G.a k * G.b k - ∑ k, G.b' k * G.a' k := by
    simp only [ConvexMeasureNs1070.T, ConvexMeasureNs1070.L, ConvexMeasureNs1070.Λ, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, neg_smul, sub_neg_eq_add, smul_add, smul_smul, I_mul_I]
    abel
  have S : ∀ j, G.σ 1 * G.a j = G.b' j * G.σ 1 ∧ G.σ 1 * G.b' j = G.a j * G.σ 1 := fun j => matrix_linear_eq_lem_2540 pl hT matrixLinearDef_1292 (wt j).1 (wt j).2.2.2.1
    ((core_arithmetic_le_lem (fun k => G.complexAnalyticDef_42 _ _) fun k => G.complexAnalyticDef_42 _ _).trans (by simp))
    ((core_arithmetic_le_lem (fun k => (add_comm _ _).trans (A2 j _)) fun k => A1 j _).trans (by simp [Pi.single_apply, ConvexMeasureNs1070.b']))
    ((core_arithmetic_le_lem (fun k => A2 k _) fun k => MatrixLinearNs224 k _).trans (by simp [Pi.single_apply, apply_ite (starRingEnd ℂ)]))
    ((core_arithmetic_le_lem (fun k => matrix_linear_eq_zero_lem_714 (i0 _ _) (i0 _ _)) fun k => matrix_linear_eq_zero_lem_114 (i0 _ _) (i0 _ _)).trans (by simp))
  rw [ConvexMeasureNs1070.sumDef_80, _root_.sum_apply, mul_pow, mul_assoc]
  refine matrix_linear_le_lem_2338 hs hp fun j => ?_
  have mvpoly_poly_eq_lem_1986 := matrix_linear_le_lem_378 hs hp (P := G.a' j) (P' := G.a j) (s := 1)
    (fun x y => ((c1 0 _).2.2.1 x _).trans (congrArg (G.q x) (congrArg (fun f : V →L[ℂ] V => f y) (S j).1).symm)) ((A1 j _).trans (by simp)) u
  have hξ := matrix_linear_eq_lem_6810 X j
  have hb : ∀ w, normSq ((mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X) w) ≤ c ^ 2 * ∑ k, normSq (w k) := fun w => by
    have := hX w
    rw [sum_eq_lem_26, sum_eq_lem_26] at this
    exact (Finset.single_le_sum (f := fun k => normSq (norm_sum_le_lem X w k)) (fun k _ => normSq_nonneg _) (Finset.mem_univ j)).trans this
  generalize mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem X = ξ at hξ hb
  have e1 : val_lt_lem_128 ξ = ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • mvpoly_poly_tot_deg_le_lem_236 k := ContinuousLinearMap.ext fun w => by
    show starRingEnd ℂ (ξ w) = _
    rw [ex hξ w]
    simp [mvpoly_poly_tot_deg_le_lem_236, mul_comm]
  have polynomial_rings_eq_lem_4406 := matrix_linear_le_lem_378 hs hp (P := G.e ξ) (P' := ∑ k, starRingEnd ℂ (ξ (Pi.single k 1)) • G.b' k) (s := ∑ k, normSq (ξ (Pi.single k 1)))
    (fun x y => (G.polynomial_rings_eq_lem_5644 _ _ _).trans (congrArg (G.q x) (by
      simp only [e1, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (congrArg (fun f : V →L[ℂ] V => f y) (S k).2).symm))) (by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ConvexMeasureNs1070.b', MatrixLinearNs2338 ξ hξ, smul_smul, normSq_eq_conj_mul_self]) (G.a' j u)
  have h3 := hb fun k => ξ (Pi.single k 1)
  rw [ex hξ] at h3
  simp only [← normSq_eq_conj_mul_self, ← ofReal_sum, normSq_ofReal] at h3
  have s0 : 0 ≤ ∑ k, normSq (ξ (Pi.single k 1)) := Finset.sum_nonneg fun k _ => normSq_nonneg _
  generalize ∑ k, normSq (ξ (Pi.single k 1)) = s at polynomial_rings_eq_lem_4406 h3 s0
  have s1 : s ≤ c ^ 2 := by
    rcases s0.eq_or_lt with h | h
    · exact h ▸ sq_nonneg c
    · exact le_of_mul_le_mul_right h3 h
  exact polynomial_rings_eq_lem_4406.trans (mul_le_mul s1 (mvpoly_poly_eq_lem_1986.trans_eq (one_mul _)) (hp _) (sq_nonneg c))
end MatrixLinearNs628

theorem matrix_linear_eq_lem_8578 : TensorLiouvilleStruct28 → IsDetNormNeZeroPred → IsContDetNormEqPred → IsSumEqZeroPred20 → IsDetNeZeroPred2 → IsConvexMeasureNeZeroPred8 → IsConvexMeasureLePred144 := by
  intro pl matrix_linear_eq_lem_6526 convexMeasureDef_662 dl fl matrix_linear_iff_lem_120 n V _ _ _ G g X c p hX u
  obtain ⟨-, -, A, A', a, a', r, l, d, rfl⟩ := (matrix_linear_eq_lem_6526 n).2.1 g p
  obtain ⟨g1, g2, -, -, artin_galois_eq_lem_1364, -⟩ := convexMeasureDef_662 n V G
  obtain ⟨-, -, -, n1, -, polynomial_rings_not_lem_24⟩ := (matrix_linear_eq_lem_6526 n).1 A a
  have k := (((dl n V G).2.2.2.1 A (A ∘L X ∘L A') X (by
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, l, ContinuousLinearMap.comp_id])).2 a).1
  have s := ((fl n V G 1 PosDef.one).2.2.2.2.2.2.2 A a d.ne').2.2.2.2
  have H : ∀ v, (G.q (G.Γ A v) (G.σ (pull A 1) (G.Γ A v))).re = A.det * (G.q v (G.σ 1 v)).re := fun v => by
    rw [← show G.Γ A (G.σ 1 v) = G.σ (pull A 1) (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) s, artin_galois_eq_lem_1364, re_ofReal_mul]
  obtain ⟨v, rfl⟩ : ∃ v, G.Γ A v = u := ⟨G.Γ A' u, congrArg (fun f : V →L[ℂ] V => f u) (show G.Γ A * G.Γ A' = 1 by rw [← g2, l, g1])⟩
  rw [← show G.Γ A (G.sumDef_80 (A ∘L X ∘L A') v) = G.sumDef_80 X (G.Γ A v) from congrArg (fun f : V →L[ℂ] V => f v) k, H, H, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (MatrixLinearNs628.mvpoly_poly_eq_lem pl dl matrix_linear_iff_lem_120 G _ c (fun w => ?_) v) d.le
  have := hX (A' w)
  rw [(polynomial_rings_not_lem_24 1).2.1, (polynomial_rings_not_lem_24 1).2.1, show A (A' w) = w from congrArg (fun f : E n →L[ℝ] E n => f w) r] at this
  rw [(n1 _).1, (((matrix_linear_eq_lem_6526 n).1 A' a').2.2.2.1 X).2]
  exact this

end ProjectiveVarieties.CoreArithmeticNs3214
