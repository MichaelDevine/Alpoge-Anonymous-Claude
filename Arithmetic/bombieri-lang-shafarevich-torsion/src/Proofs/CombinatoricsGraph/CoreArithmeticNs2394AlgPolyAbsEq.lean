import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

noncomputable section

open Polynomial Complex

namespace ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2394

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem poly_abs_eq_lem_2 {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem det_eq_lem_278 {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem combinatorics_graph_eq_lem_3038 {m : ℕ} {T t : A} (hT : IsTensorLiouvilleEqZeroPred2 m T) (ht : t * t = 1) (hc : Commute T t) : IsTensorLiouvilleEqZeroPred2 (m + 1) (T + t) := by
  unfold IsTensorLiouvilleEqZeroPred2 at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (coreArithmeticDef_22 (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (coreArithmeticDef_22 m) * (X - C (coreArithmeticDef_22 m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (coreArithmeticDef_22 m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : coreArithmeticDef_22 (m + 1) j = coreArithmeticDef_22 m j + 1 := by simp only [coreArithmeticDef_22]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (coreArithmeticDef_22 (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (coreArithmeticDef_22 m) * (X - C (coreArithmeticDef_22 (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : coreArithmeticDef_22 (m + 1) (j + 1) = coreArithmeticDef_22 m j - 1 := by simp only [coreArithmeticDef_22]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have linear_recurrence_eq_lem_486 := poly_abs_eq_lem_2 g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (coreArithmeticDef_22 (m + 1)))
  have linear_recurrence_eq_lem_500 := poly_abs_eq_lem_2 g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (coreArithmeticDef_22 (m + 1)))
  rw [f1, mul_zero] at linear_recurrence_eq_lem_486
  rw [f2, mul_zero] at linear_recurrence_eq_lem_500
  apply det_eq_lem_278
  linear_combination (norm := noncomm_ring) linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500

theorem card_sum_mem_lem_68 {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    IsTensorLiouvilleEqZeroPred2 s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsTensorLiouvilleEqZeroPred2, Lagrange.nodal_eq, coreArithmeticDef_22]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact combinatorics_graph_eq_lem_3038 ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem combinatorics_graph_eq_lem_3450 (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem combinatorics_graph_eq_zero_lem_520 {x₁ x₂ y₁ y₂ : A} (h_step_hyp_13094 : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (h_step_hyp_13280 : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • h_step_hyp_13094 + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • h_step_hyp_13280

def matrixDef_2 {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem combinatorics_graph_eq_lem_1022 {n : ℕ} (j k : Fin n) : matrixDef_2 j k = matrixDef_2 k j := by simp only [matrixDef_2, eq_comm]

structure CombinatoricsGraphAlgNs {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  matrix_linear_eq_lem_2192 : ∀ j k, a j * a k + a k * a j = 0
  matrixLinearDef_184 : ∀ j k, a j * b k + b k * a j = 0
  matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ j k, b j * b k + b k * b j = 0
  prop_fld_1820 : ∀ j k, a' j * a' k + a' k * a' j = 0
  prop_fld_1874 : ∀ j k, a' j * b' k + b' k * a' j = 0
  prop_fld_1384 : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = matrixDef_2 j k • 1
  sum_ne_zero_lem_32 : ∀ j k, a j * b' k + b' k * a j = 0
  prop_fld_164 : ∀ j k, b j * a' k + a' k * b j = 0
  prop_fld_1236 : ∀ j k, b j * b' k + b' k * b j = matrixDef_2 j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem CombinatoricsGraphAlgNs.core_arithmetic_le_lem_94 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.matrix_linear_eq_lem_2192 j k - h.sum_ne_zero_lem_32 j k + s • h.sum_ne_zero_lem_32 k j - s • h.prop_fld_1384 j k

theorem CombinatoricsGraphAlgNs.core_arithmetic_le_lem_5742 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * matrixDef_2 j k) • 1 := by
  have e := h.prop_fld_1236 k j
  rw [combinatorics_graph_eq_lem_1022] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.matrixLinearDef_184 j k + s • h.prop_fld_1874 k j - s • e

theorem CombinatoricsGraphAlgNs.core_arithmetic_le_lem_1694 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * matrixDef_2 j k) • 1 := by
  have e := h.aa' k j
  rw [combinatorics_graph_eq_lem_1022] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.prop_fld_1874 j k + s • h.matrixLinearDef_184 k j - s • h.prop_fld_1236 j k

theorem CombinatoricsGraphAlgNs.combinatorics_graph_eq_lem_50 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.prop_fld_1820 j k - h.prop_fld_164 k j + s • h.prop_fld_164 j k - s • h.matrix_det_ne_zero_of_lin_indep_lem_4 j k

def coeff_abs_eq_zero_lem (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem CombinatoricsGraphAlgNs.core_arithmetic_eq_lem_9912 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    coeff_abs_eq_zero_lem a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * coeff_abs_eq_zero_lem a b a' b' k = ((1 - s) * matrixDef_2 j k) • (a k - b' k) := by
  rw [coeff_abs_eq_zero_lem, combinatorics_graph_eq_lem_3450 _ _ _ _ _ (h.core_arithmetic_le_lem_94 s j k) (h.core_arithmetic_le_lem_5742 s j k), zero_smul, sub_zero]

theorem CombinatoricsGraphAlgNs.polynomial_rings_eq_lem_72 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j k : Fin n) :
    coeff_abs_eq_zero_lem a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * coeff_abs_eq_zero_lem a b a' b' k = -(((1 - s) * matrixDef_2 j k) • (a' k - b k)) := by
  rw [coeff_abs_eq_zero_lem, combinatorics_graph_eq_lem_3450 _ _ _ _ _ (h.core_arithmetic_le_lem_1694 s j k) (h.combinatorics_graph_eq_lem_50 s j k), zero_smul, zero_sub]

theorem CombinatoricsGraphAlgNs.sum_eq_lem_416 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, coeff_abs_eq_zero_lem a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, coeff_abs_eq_zero_lem a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.core_arithmetic_eq_lem_9912 s j k]
  simp [matrixDef_2]

theorem CombinatoricsGraphAlgNs.SchemesCurvesNs588 (h : CombinatoricsGraphAlgNs a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, coeff_abs_eq_zero_lem a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, coeff_abs_eq_zero_lem a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.polynomial_rings_eq_lem_72 s j k]
  simp [matrixDef_2]

theorem CombinatoricsGraphAlgNs.matrixLinearDef_1292 (h : CombinatoricsGraphAlgNs a b a' b') : IsTensorLiouvilleEqZeroPred2 n (∑ k, coeff_abs_eq_zero_lem a b a' b' k) := by
  have := card_sum_mem_lem_68 (coeff_abs_eq_zero_lem a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.core_arithmetic_le_lem_94 (-1) j j
    have e2 := h.core_arithmetic_le_lem_5742 (-1) j j
    have matrix_linear_eq_lem_9940 : ((1 - -1) * matrixDef_2 j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [matrixDef_2, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [matrix_linear_eq_lem_9940] at e2
    rw [zero_smul] at e1
    have matrix_linear_eq_lem_662 : (a j - b' j) * (a j - b' j) = 0 := det_eq_lem_278 (by rw [e1, add_zero])
    unfold coeff_abs_eq_zero_lem
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - matrix_linear_eq_lem_662 * q * q
  · have e1 := h.core_arithmetic_eq_lem_9912 (-1) k j
    have e2 := h.polynomial_rings_eq_lem_72 (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, matrixDef_2, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (coeff_abs_eq_zero_lem a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (coeff_abs_eq_zero_lem a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem CombinatoricsGraphAlgNs.TensorLiouvilleStruct26 (hP : TensorLiouvilleStruct28) (h : CombinatoricsGraphAlgNs a b a' b') (j : Fin n) (σ : A) (hσ : σ = sumDef_8 n (∑ k, coeff_abs_eq_zero_lem a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, core_arithmetic_ne_zero_lem_70, -⟩ := hP A n (∑ k, coeff_abs_eq_zero_lem a b a' b' k)
  obtain ⟨-, -, -, -, -, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := core_arithmetic_ne_zero_lem_70 h.matrixLinearDef_1292
  have e1 := h.sum_eq_lem_416 1 j
  have e2 := h.SchemesCurvesNs588 1 j
  have matrix_linear_eq_lem_9940 := h.sum_eq_lem_416 (-1) j
  have matrix_linear_eq_lem_662 := h.SchemesCurvesNs588 (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  rw [← neg_smul] at matrix_linear_eq_lem_662
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have linear_recurrence_eq_lem_228 := (core_arithmetic_exists_lem_182 _ matrix_linear_eq_lem_9940).2.2
  have linear_recurrence_eq_lem_836 := (witt_subspace_eq_lem_336 _ matrix_linear_eq_lem_662).2.2
  rw [← hσ] at f1 f2 linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836
  refine ⟨det_eq_lem_278 ?_, det_eq_lem_278 ?_, det_eq_lem_278 ?_, det_eq_lem_278 ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + linear_recurrence_eq_lem_228
  · linear_combination (norm := noncomm_ring) f1 - linear_recurrence_eq_lem_228
  · linear_combination (norm := noncomm_ring) f2 + linear_recurrence_eq_lem_836
  · linear_combination (norm := noncomm_ring) f2 - linear_recurrence_eq_lem_836

theorem combinatorics_graph_eq_lem_2206 (hP : TensorLiouvilleStruct28) {L Λ h N : A} (hs : TensorLiouvilleStruct50 L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : IsTensorLiouvilleEqZeroPred2 n (N + I • (L - Λ))) : sumDef_8 n (N + I • (L - Λ)) * Λ = -(L * sumDef_8 n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, core_arithmetic_ne_zero_lem_70, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := core_arithmetic_ne_zero_lem_70 hg
  have matrix_linear_eq_lem_12938 : Commute N h := hs.prop_fld_2216 ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.prop_fld_2216
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have matrix_linear_le_lem_238 : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : ConvexMeasureNs1494 (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold ConvexMeasureNs1494
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • matrix_linear_eq_lem_12938.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • matrix_linear_le_lem_238 - (2 : ℂ) • hI
  have e2 : ConvexMeasureNs1494 (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold ConvexMeasureNs1494
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • matrix_linear_eq_lem_12938.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • matrix_linear_le_lem_238 + (2 : ℂ) • hI
  have linear_recurrence_eq_lem_96 := (p1 _ _ e0).2
  have f1 := (core_arithmetic_exists_lem_182 _ e1).2.2
  have f2 := (witt_subspace_eq_lem_336 _ e2).2.2
  generalize sumDef_8 n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine det_eq_lem_278 (det_eq_lem_278 ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - linear_recurrence_eq_lem_96 - linear_recurrence_eq_lem_96

end alg

theorem combinatorics_graph_lt_lem_374 {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := det_eq_lem_278 (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have linear_recurrence_eq_lem_486 : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v core_arithmetic_eq_lem_15176 => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [core_arithmetic_eq_lem_15176, map_zero, add_zero] at this
  have linear_recurrence_eq_lem_500 : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk core_arithmetic_eq_lem_15176 => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [core_arithmetic_eq_lem_15176, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact linear_recurrence_eq_lem_486 _ _ _ (h k (by simp [e, hk]))
    have log_sum_prod_exists_lem : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact linear_recurrence_eq_lem_486 _ _ _ (linear_recurrence_eq_lem_500 _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this log_sum_prod_exists_lem) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ log_sum_prod_exists_lem) (ih _ z m1)

end ProjectiveVarieties.CoreArithmeticNs3214.CoreArithmeticNs2394
