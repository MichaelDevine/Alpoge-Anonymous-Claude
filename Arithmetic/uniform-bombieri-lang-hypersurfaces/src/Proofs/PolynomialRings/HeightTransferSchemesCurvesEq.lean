import Proofs.CoreArithmetic.HeightTransferPolynomialRingsStruct264
import Proofs.ArtinGalois.HeightTransferPolynomialRingsEq

noncomputable section

namespace Arithmetic2.HeightTransfer

open MvPolynomial Module MilnorWood MilnorWood.Cone ArtinGaloisNs784

theorem schemes_curves_eq_of_mvpoly_poly_lem_62 {K σ : Type} [Field K] {P : MvPolynomial σ ℤ} {e : ℕ} (h : P.IsHomogeneous e) (x : σ → K) (c : K) :
    aeval (fun i => x i / c) P = aeval x P / c ^ e := by
  rw [P.as_sum, map_sum, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
  have deg : ∑ i ∈ v.support, v i = e := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 core_arithmetic_eq_lem_15176)
  simp only [aeval_monomial, Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, deg,
    mul_div_assoc]

theorem val_iff_lem_202 {K : Type} [Field K] (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]

theorem matrix_det_prod_eq_lem_74 {K : Type} [Field K] [CharZero K] {n : ℕ} (D : Fin n → Derivation ℚ K K) {z : Fin n → K}
    (hz : ∀ i, z i ≠ 0) : (∏ i, z i) * matrixLinearDef_1496 D z = (Matrix.of fun i j => D j (z i)).det := by
  rw [matrixLinearDef_1496, ← Matrix.det_mul_row, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [mul_div_cancel₀, hz]

variable {M r : ℕ} (X : ConvexMeasureIncNs M) {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}

def ConvexMeasureIncNs.IsMatrixLinearLtPred32 (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (j : Fin r) (b : Fin (M + 1)) : X.K :=
  aeval X.x (B j) * X.x b ^ (∑ l, e l - e j)

theorem ConvexMeasureIncNs.val_sum_eq_lem (hB : ∀ j, (B j).IsHomogeneous (e j)) (O : ValuationSubring X.K) {b : Fin (M + 1)}
    (hb : X.x b ≠ 0) (j : Fin r) (c : Fin (M + 1)) : O.valuation (X.IsMatrixLinearLtPred32 B e j c) =
      O.valuation (aeval (fun i => X.x i / X.x b) (B j)) * O.valuation (X.x c / X.x b) ^ (∑ l, e l - e j) *
        O.valuation (X.x b ^ ∑ l, e l) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (fun l _ => Nat.zero_le (e l)) (Finset.mem_univ j))
  rw [← map_pow, ← map_mul, ← map_mul, schemes_curves_eq_of_mvpoly_poly_lem_62 (hB j), ConvexMeasureIncNs.IsMatrixLinearLtPred32, hd, Nat.add_sub_cancel_left, pow_add, div_pow]
  congr 1
  field_simp

theorem ConvexMeasureIncNs.val_sum_le_lem_18 (hB : ∀ j, (B j).IsHomogeneous (e j)) (O : ValuationSubring X.K) {b : Fin (M + 1)}
    (hb : X.x b ≠ 0) (hx : ∀ i, X.x i / X.x b ∈ O) (j : Fin r) (c : Fin (M + 1)) : O.valuation (X.IsMatrixLinearLtPred32 B e j c) ≤
      O.valuation (aeval (fun i => X.x i / X.x b) (B j)) * O.valuation (X.x b ^ ∑ l, e l) := by
  rw [X.val_sum_eq_lem hB O hb]
  exact mul_le_mul' (mul_le_of_le_one_right' (pow_le_one' ((O.valuation_le_one_iff _).2 (hx c)) _)) le_rfl

theorem ConvexMeasureIncNs.convex_measure_exists_lem_112 (O : ValuationSubring X.K) : ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (X.x b)
  have ne : X.x b ≠ 0 := fun h => by simpa [h, X.one] using hb 0
  exact ⟨b, ne, fun i => (val_iff_lem_202 O ne).2 (hb i)⟩

theorem ConvexMeasureIncNs.AbelianHeightsNs520.convex_measure_mem_lem_12 {X : ConvexMeasureIncNs M} (matrix_linear_mem_of_val_lem : ValStruct42) (hB : ∀ j, (B j).IsHomogeneous (e j)) {m k : ℕ} {f : X.K}
    (h : X.AbelianHeightsNs520 B m k f) (A : Subalgebra ℚ X.K) (fg : A.FG) (smooth : Algebra.FormallySmooth ℚ A)
    (mvpoly_poly_exists_lem_126 : IsFractionRing A X.K) {z : Fin X.n → X.K} (basis : IsTranscendenceBasis ℚ z) (hz : ∀ i, z i ∈ A)
    (span : ∀ w ∈ A, ∃ c : Fin X.n → X.K, (∀ i, c i ∈ A) ∧
      KaehlerDifferential.D ℚ X.K w = ∑ i, c i • KaehlerDifferential.D ℚ X.K (z i))
    (D : Basis (Fin X.n) X.K (Derivation ℚ X.K X.K)) (dual : ∀ i j, D j (z i) = if i = j then 1 else 0) {γ : X.K}
    (hγ : ∀ u, X.combinatorics_graph_le_lem_16 u = γ * matrixLinearDef_1496 D u) (a : Fin X.n → ℕ) {b c : Fin (M + 1)} {j : Fin r} (hb : X.x b ≠ 0)
    (hx : ∀ i, X.x i / X.x b ∈ A) (ne : X.IsMatrixLinearLtPred32 B e j c ≠ 0)
    (monomial : (∏ i, z i ^ a i) * X.x b ^ (∑ l, e l) / X.IsMatrixLinearLtPred32 B e j c ∈ A) :
    f / (X.x b ^ k * (γ / ∏ i with 0 < a i, z i) ^ m) ∈ A := by
  by_contra no
  obtain ⟨O, div, le, out, combinatoricsGraphDef_72⟩ := matrix_linear_mem_of_val_lem X.n ⟨X.K, z, D, basis, fun i j => by rw [dual, if_congr eq_comm rfl rfl],
    (polynomial_rings_eq_lem_74 X).fg⟩ A fg smooth mvpoly_poly_exists_lem_126 hz (fun i w hw => by
      obtain ⟨c, hc, e⟩ := span w hw
      have := congrArg (D i).liftKaehlerDifferential e
      simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, dual, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact this ▸ hc i) _ no
  have polynomial_rings_eq_lem_4130 := fun i => le _ (hx i)
  obtain ⟨u, u₀, mem, units⟩ := h O b div hb polynomial_rings_eq_lem_4130
  have matrix_linear_mem_lem_1936 := fun i => (O.valuation_le_one_iff _).2 (le _ (hz i))
  have wall : (∏ i with 0 < a i, z i) * matrixLinearDef_1496 D u ∈ O := by
    have h_mem_hyp_434 : ∏ i with 0 < a i, z i ∈ O := prod_mem fun i _ => le _ (hz i)
    refine ((O.valuation_le_one_iff _).2 h_mem_hyp_434).eq_or_lt.elim (fun one => mul_mem h_mem_hyp_434 ((combinatoricsGraphDef_72 u).1 (units ⟨j, ?_⟩)))
      ((combinatoricsGraphDef_72 u).2 _)
    rw [map_prod, Finset.prod_eq_one_iff_of_le_one fun i _ => matrix_linear_mem_lem_1936 i] at one
    have unit : O.valuation (∏ i, z i ^ a i) = 1 := by
      rw [map_prod]
      refine Finset.prod_eq_one fun i _ => ?_
      rcases (a i).eq_zero_or_pos with h | h
      · rw [h, pow_zero, map_one]
      · rw [map_pow, one i (by simpa using h), one_pow]
    have := ((val_iff_lem_202 O ne).1 (le _ monomial)).trans (X.val_sum_le_lem_18 hB O hb polynomial_rings_eq_lem_4130 j c)
    rw [map_mul, unit] at this
    exact le_antisymm ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 O polynomial_rings_eq_lem_4130 _))
      (le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hb))))
  rw [hγ] at u₀ mem
  have l₀ := right_ne_zero_of_mul u₀
  refine out ?_
  convert mul_mem mem (pow_mem wall m) using 1
  simp only [mul_pow, div_pow]
  field_simp

end Arithmetic2.HeightTransfer
