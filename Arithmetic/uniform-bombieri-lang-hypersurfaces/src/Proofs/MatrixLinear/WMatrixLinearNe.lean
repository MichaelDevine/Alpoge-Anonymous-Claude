import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.PolynomialRings.WMatrixDetProd
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3826.W
open UniformPoints2.W UniformBounds Set
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)

theorem matrix_linear_ne_zero_lem_208 (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (abelian_heights_le_lem_94 : UniformPoints2.W.IsAbsExistsPred366) (log : UniformPoints2.W.IsPolynomialRingsEqPred1598) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.W.IsPolynomialRingsExistsPred174 := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ ξ top s m g one rel IsNormLePred22 H
  refine submodule_iff_lem_30.2 fun O hO => ?_
  have s0 : s ≠ 0 := nat_deg_exists_lem_2 (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have MatrixLinearNs996 : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, h_mem_hyp_1798, coreArithmeticDef_1982, matrix_linear_le_lem_368⟩ := IsNormLePred22 O hO.2
  obtain ⟨h_ne_hyp_348, h_ne_zero_hyp_1158, hA⟩ := matrix_linear_le_lem_368.mem
  obtain ⟨contDerivSumDef, sum_exists_lem_330, -⟩ := matrix_linear_le_lem_368.deriv_sum_eq_of_coeff_lem
  obtain ⟨ConvexMeasureNs1902, matrix_eq_zero_lem_168⟩ := (matrixLinearDef_1116 k K fg σ h sum_exists_lem_330.tb).2 z D polynomial_rings_iff_lem_218
  have h0 : ∀ j, h j ≠ 0 := sum_exists_lem_330.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', ArtinGaloisNs1868 k σ A O' → (g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (polynomial_rings_eq_lem_5734 k K fg σ h contDerivSumDef sum_exists_lem_330 ∅ A β matrix_linear_le_lem_368).2 O' pa
    obtain ⟨a1, u, i, du, core_arithmetic_mem_lem_1174⟩ := pa
    obtain ⟨IsConvexMeasureLePred102, artinGaloisDef_1218, ⟨π, un⟩, core_arithmetic_le_lem_3474, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β h_ne_hyp_348)).eq_or_lt with e | e
    · obtain ⟨w, h_mem_hyp_434, hw⟩ := H O' u h i du (.inl ⟨fun j n => h_mem_hyp_1798 (core_arithmetic_mem_lem_1174 j n), range_subset_iff.2 fun j => h_mem_hyp_1798 (hA j), c1 e⟩)
      obtain ⟨-, D', f', abs_ne_zero_lem_140⟩ := c1 e
      rw [matrix_eq_zero_lem_168 D' f' w] at hw
      refine ⟨idealDef_4 (t := 1) ConvexMeasureNs1902 h_ne_zero_hyp_1158 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((matrix_det_prod_le_lem_8 O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (abs_ne_zero_lem_140 a _ trivial (h_mem_hyp_434 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [val_iff_lem_160 (h0 j), map_pow, e, one_pow, matrix_linear_le_lem_368.unit O' IsConvexMeasureLePred102.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have matrix_exists_lem_224 : IsMvpolyPolyValNeZeroPred k O' (Function.update u i β) i := matrix_eq_lem_724 IsConvexMeasureLePred102.2 du.1 artinGaloisDef_1218 du.2.2 h_ne_zero_hyp_1158 e
      have h_mem_hyp_202 : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact h_mem_hyp_1798 h_ne_hyp_348
        · rw [Function.update_of_ne q]
          exact h_mem_hyp_1798 (core_arithmetic_mem_lem_1174 j q)
      have IsNormAbsLtPred : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := h_mem_hyp_1798 m
        exact ((abelian_heights_le_lem_94 k K fg σ z D polynomial_rings_iff_lem_218 ι ξ top s _ i one rel (range_subset_iff.2 h_mem_hyp_202)).2 O' π matrix_exists_lem_224 un).2.1 l a0
      have polynomial_rings_eq_lem_6110 := H O' _ h i matrix_exists_lem_224 (.inr fun j => by
        obtain ⟨a, matrix_linear_eq_lem_13958⟩ := h_mem_hyp_202 j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, matrix_linear_eq_lem_13958]⟩)
      have hw := ((val_exists_lem_172 k K fg σ z D polynomial_rings_iff_lem_218 O' IsConvexMeasureLePred102).2.1 _ i m g 1 (core_arithmetic_le_lem_3474 π un) (by rwa [Function.update_self])).1 polynomial_rings_eq_lem_6110
      rw [matrix_eq_zero_lem_168 contDerivSumDef sum_exists_lem_330] at hw
      refine ⟨idealDef_4 ConvexMeasureNs1902 h_ne_zero_hyp_1158 hw ((polynomial_rings_ne_zero_lem_414 O' _ h _ i (val_abs_ne_zero_lem_4 k K fg σ O' _ i (core_arithmetic_le_lem_3474 π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (IsNormAbsLtPred β h_ne_hyp_348 h_ne_zero_hyp_1158), fun j => ?_⟩
      rw [val_iff_lem_160 (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (IsNormAbsLtPred _ (hA j) (h0 j))
  have core_arithmetic_le_lem_4728 := polynomial_rings_eq_lem_2624 k K fg σ z D polynomial_rings_iff_lem_218 A (mvpoly_poly_exists_of_ideal_prime_lem sum_exists_lem_330.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 coreArithmeticDef_1982
  have core_arithmetic_le_lem_2850 := fun j => (val_iff_lem_160 (h0 j)).1 (polynomial_rings_eq_lem_2624 k K fg σ z D polynomial_rings_iff_lem_218 A (mvpoly_poly_exists_of_ideal_prime_lem sum_exists_lem_330.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 coreArithmeticDef_1982)
  have mvpoly_poly_eq_lem_1986 := (O.valuation_le_one_iff β).2 (coreArithmeticDef_1982 β h_ne_hyp_348)
  rcases val_iff_lem_404 k K fg σ z D polynomial_rings_iff_lem_218 O hO with a | ⟨v, i, matrix_linear_prop_lem_322, un⟩
  · obtain ⟨w, h_mem_hyp_434, hw⟩ := a (IsDerivExistsPred14 D h / ∏ j, h j)
    refine ⟨w, h_mem_hyp_434, polynomial_rings_le_lem_6 (t := 1) ConvexMeasureNs1902 P0 h_ne_zero_hyp_1158 MatrixLinearNs996 core_arithmetic_le_lem_4728 (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (IsDerivExistsPred14 D h))] at hw
  obtain ⟨-, wittSubspaceDef_448, -, -, combinatorics_graph_eq_lem_3330, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O v i matrix_linear_prop_lem_322
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨CoreArithmeticNs1746, integralDef_28, -⟩, r⟩ := matrixLinearDef_1116 k K fg σ v matrix_linear_prop_lem_322.1
    refine ⟨v, wittSubspaceDef_448, polynomial_rings_le_lem_6 ConvexMeasureNs1902 P0 h_ne_zero_hyp_1158 MatrixLinearNs996 core_arithmetic_le_lem_4728 q ?_⟩
    rw [(r z D polynomial_rings_iff_lem_218).2 CoreArithmeticNs1746 integralDef_28 h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (combinatorics_graph_eq_lem_3330 CoreArithmeticNs1746 integralDef_28 h).1 _
  rcases log k K fg σ z D polynomial_rings_iff_lem_218 O v h i (s ^ 4) matrix_linear_prop_lem_322 un (fun j => ⟨coreArithmeticDef_1982 _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (core_arithmetic_le_lem_2850 j))⟩) with a | ⟨i₀, y, matrix_exists_lem_224, e, r⟩
  · exact ⟨v, wittSubspaceDef_448, polynomial_rings_le_lem_6 (t := 1) ConvexMeasureNs1902 P0 h_ne_zero_hyp_1158 MatrixLinearNs996 core_arithmetic_le_lem_4728 (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ matrix_exists_lem_224 (.inr fun j => ?_)
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ := h_mem_hyp_1798 (hA j)
  obtain ⟨b, artin_galois_le_lem_2990⟩ := h_mem_hyp_1798 (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, artin_galois_le_lem_2990, c, e]⟩
  · exact ⟨a, b, by rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]; exact r j c⟩

end UniformPoints2.CoreArithmeticNs3826.W
