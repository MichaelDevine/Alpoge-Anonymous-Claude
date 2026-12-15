module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
import Proofs.MatrixLinear.DivisorialModelsAbelianHeightsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels
open Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs1686

theorem polynomial_rings_prop_lem_1006 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : IsPolynomialRingsExistsPred308 a g z) : IsPolynomialRingsExistsPred308 a g' z := by
  obtain ⟨hb, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hb, hn, s, hs, w, fun l => artin_galois_prop_lem_3028 h (hw l), hgen⟩

theorem polynomial_rings_prop_lem_738 {a g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsPolynomialRingsLePred166 a P T)
    (h : IsWittSubspaceLePred70 g P T) : IsPolynomialRingsExistsPred308 a g (P.x ∘ T) :=
  ⟨hT.1, hT.2.1, P.M + 1, hT.2.2, P.x, h.2.2.1, P.adjoin_x⟩

end PolynomialRingsNs1686

open PolynomialRingsNs1686 Arithmetic2.DivisorialModels.PolynomialRingsNs1686 in
theorem polynomial_rings_eq_lem_5284 : PolynomialRingsNs1842.PolynomialRingsNs1686 := by
  intro h_finite_hyp_38 a G G' hG hRb hSt g P T e s t b O u h_step_hyp_51402 hR h_step_hyp_50426 hu hunit
  obtain ⟨h_le_hyp_15198, h_step_hyp_15350, -, he, ht, hb, polynomial_rings_eq_lem_496, hreg⟩ := hR
  obtain ⟨h_step_hyp_55894, h_lt_hyp_1466⟩ := hu
  have hT := hG.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ i, g ≤ G^[i] g := fun i => hT.core_arithmetic_le_lem_262 i g
  have law := hT.field P.K P.n (P.x ∘ T) h_step_hyp_51402.1 h_step_hyp_51402.2.1
  have am := hT.core_arithmetic_eq_lem_13166 ⟨P.K, Fin P.n, P.x ∘ T, h_step_hyp_51402.1.1⟩
  have h_step_hyp_47934 : matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ≠ 0 := fun h => h_lt_hyp_1466 (by rw [abelian_heights_eq_lem_1862, h, zero_div])
  obtain ⟨hind, D, h_le_hyp_4568, hchain⟩ := (h_finite_hyp_38 P.K P.n P.deriv_sum_eq_of_coeff_lem u).2 h_step_hyp_47934
  have h_det_eq_hyp_6 := (h_finite_hyp_38 P.K P.n D u).1 h_le_hyp_4568
  obtain ⟨h_step_hyp_28284, matrix_linear_mem_lem_1702⟩ := hRb g P.K P.n (P.x ∘ T) u (polynomial_rings_prop_lem_738 h_step_hyp_51402 h_le_hyp_15198) hind h_step_hyp_55894
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) (P.x ∘ T) (m : P.K) :=
    fun m hm => (am g b b hb hb).2.2.2.2.2 m hm
  have diff_deriv_eq_lem_12 : ∀ l i, AlgOfSize (G g) (P.x ∘ T) (P.deriv_sum_eq_of_coeff_lem l ((P.x ∘ T) i)) := by
    intro l i
    change AlgOfSize _ _ (P.deriv_sum_eq_of_coeff_lem l (P.x (T i)))
    rw [h_step_hyp_15350 i l]
    split_ifs
    · simpa using hconst 1 (by simp [Nat.one_le_two_pow])
    · simpa using hconst 0 (by simp)
  have matrix_eq_zero_lem_168 : AlgOfSize (G^[3] g) (P.x ∘ T) (matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u) :=
    law.det (G (G g)) (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (u i))
      fun i j => law.deriv (G g) (P.deriv_sum_eq_of_coeff_lem j) (u i) (diff_deriv_eq_lem_12 j) (artin_galois_prop_lem_3028 (mvpoly_poly_ideal_exists_lem_42 1) (h_step_hyp_55894 i))
  have hc : AlgOfSize (G^[4] g) (P.x ∘ T) (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e) := by
    have hw : ∀ l, AlgOfSize (G^[3] g) (P.x ∘ T) (![b, matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u] l) := by
      intro l
      fin_cases l
      · exact artin_galois_prop_lem_3028 (mvpoly_poly_ideal_exists_lem_42 3) hb
      · exact matrix_eq_zero_lem_168
    have h_step_hyp_18768 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u] (1 : MvPolynomial (Fin 2) ℤ) * (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e) =
        aeval ![b, matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[3] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, witt_subspace_prop_of_mvpoly_poly_lem_108 _ h_step_hyp_18768 ?_,
      witt_subspace_prop_of_mvpoly_poly_lem_108 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.artin_galois_le_lem_3310 3 g
    omega
  have hcu : AlgOfSize (G^[5] g) u (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e) := by
    rw [Function.iterate_succ_apply']
    exact (matrix_linear_mem_lem_1702 (G^[4] g) (mvpoly_poly_ideal_exists_lem_42 4) _).1 hc
  have h_le_hyp_3490 : G g ≤ G^[5] g := hT.combinatorics_graph_le_lem_1586 (i := 1) (by norm_num) le_rfl
  have htu : ∀ j, AlgOfSize (G^[5] g) u (t j) := fun j =>
    artin_galois_prop_lem_3028 h_le_hyp_3490 ((matrix_linear_mem_lem_1702 g le_rfl (t j)).1 (ht j))
  by_cases h_mem_hyp_3830 : ∃ x ∈ O, AlgOfSize (G (G^[5] g)) u x ∧ ∃ j, D j x ∉ O
  ·
    obtain ⟨x, h_eq_hyp_5250, hxs, j, hxj⟩ := h_mem_hyp_3830
    right
    have hxb : AlgOfSize (G^[7] g) (P.x ∘ T) x := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (matrix_linear_mem_lem_1702 _ ((mvpoly_poly_ideal_exists_lem_42 6).trans_eq (Function.iterate_succ_apply' G 5 g)) x).2 hxs
    obtain ⟨y, hy1, h_mem_hyp_2138, core_arithmetic_eq_lem_9086⟩ : ∃ y, O.valuation y = 1 ∧ D j y = D j x ∧ AlgOfSize (G^[9] g) (P.x ∘ T) y := by
      by_cases hx1 : O.valuation x = 1
      · exact ⟨x, hx1, rfl, artin_galois_prop_lem_3028 (hT.combinatorics_graph_le_lem_1586 (by norm_num) le_rfl) hxb⟩
      · have h_val_lt_hyp_24 : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).2 h_eq_hyp_5250) hx1
        have h1 : AlgOfSize (G^[8] g) (P.x ∘ T) (1 : P.K) := by
          rw [Function.iterate_succ_apply']
          have h_eq_hyp_8490 := (am (G^[7] g) x x hxb hxb).2.2.2.2.2 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
          rw [Int.cast_one] at h_eq_hyp_8490
          exact h_eq_hyp_8490
        refine ⟨1 + x, Valuation.map_one_add_of_lt _ h_val_lt_hyp_24, by simp, ?_⟩
        rw [Function.iterate_succ_apply']
        exact (am (G^[8] g) 1 x h1 (artin_galois_prop_lem_3028 (hT.combinatorics_graph_le_lem_1586 (by norm_num) le_rfl) hxb)).1
    have h_eq_hyp_4464 : ∀ l, O.valuation (Function.update u j y l) = 1 := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using hy1
      · simpa [hl] using hunit l
    have h_step_hyp_42560 : matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem (Function.update u j y) = D j x * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u := by
      rw [hchain (Function.update u j y), h_det_eq_hyp_6 j y, h_mem_hyp_2138]
    have h_coeff_ne_zero_hyp_14 : 1 < O.valuation (D j x) := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hxj
    have hlt : O.valuation (P.matrixDetDef_90 u) < O.valuation (P.matrixDetDef_90 (Function.update u j y)) := by
      rw [val_eq_lem_160 P O hunit, val_eq_lem_160 P O h_eq_hyp_4464, h_step_hyp_42560, map_mul]
      have hpos : 0 < O.valuation (matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u) := by
        rw [zero_lt_iff]
        exact (Valuation.ne_zero_iff _).2 h_step_hyp_47934
      simpa using mul_lt_mul_of_pos_right h_coeff_ne_zero_hyp_14 hpos
    refine ⟨Function.update u j y, ⟨fun l => ?_, fun h0 => ?_⟩, h_eq_hyp_4464, hlt⟩
    · rcases eq_or_ne l j with rfl | hl
      · simpa using artin_galois_prop_lem_3028 (hG.le (by norm_num : 9 ≤ 99) le_rfl) core_arithmetic_eq_lem_9086
      · simpa [hl] using artin_galois_prop_lem_3028 (hG.le (i := 0) (by norm_num) le_rfl) (h_step_hyp_55894 l)
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le')
  ·
    push_neg at h_mem_hyp_3830
    by_cases core_arithmetic_eq_lem_15176 : 1 ≤ O.valuation (b * P.matrixDetDef_90 u ^ e)
    · exact Or.inl core_arithmetic_eq_lem_15176
    exfalso
    push_neg at core_arithmetic_eq_lem_15176
    have hvc : O.valuation (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e) < 1 := by
      rwa [map_mul, map_pow, ← val_eq_lem_160 P O hunit, ← map_pow, ← map_mul]
    have hOu : SchemesCurvesSchemeNs O u := ⟨h_step_hyp_50426.1, fun l => (O.valuation_le_one_iff _).1 (hunit l).le⟩
    obtain ⟨O', log_height_le_lem_26, h_submodule_mem_hyp_78, hdom⟩ := hSt (G^[5] g) P.K O P.n u D (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e)
      (polynomial_rings_prop_lem_1006 h_le_hyp_3490 h_step_hyp_28284) h_le_hyp_4568 hOu (mul_ne_zero polynomial_rings_eq_lem_496 (pow_ne_zero _ h_step_hyp_47934)) hcu hvc h_mem_hyp_3830
    have h_step_hyp_18794 : SchemesCurvesSchemeNs O' t := ⟨fun q => by simpa using log_height_le_lem_26.1 q, fun j => (hdom _ (htu j)).1 (h_step_hyp_50426.2 j)⟩
    obtain ⟨u', h_step_hyp_16400, hu'v⟩ := hreg O' log_height_le_lem_26 h_step_hyp_18794
    have hc' := (hdom _ hcu).2 hvc
    have h_eq_hyp_2196 : O'.valuation (matrix_linear_eq_lem_128 D u') ≤ 1 :=
      (O'.valuation_le_one_iff _).2 (matrix_linear_mem_lem_1742 O' D h_submodule_mem_hyp_78 fun l => (O'.valuation_le_one_iff _).1 (h_step_hyp_16400 l).le)
    have heq : O'.valuation (b * P.matrixDetDef_90 u' ^ e) =
        O'.valuation (b * matrix_linear_eq_lem_128 P.deriv_sum_eq_of_coeff_lem u ^ e) * O'.valuation (matrix_linear_eq_lem_128 D u') ^ e := by
      rw [map_mul, map_pow, val_eq_lem_160 P O' h_step_hyp_16400, hchain u', map_mul, map_mul, map_pow, mul_pow]
      ac_rfl
    have hlt : O'.valuation (b * P.matrixDetDef_90 u' ^ e) < 1 := by
      rw [heq]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h_eq_hyp_2196 e)) hc'
    exact absurd hu'v (not_le.2 hlt)

end Arithmetic2.PolynomialRingsNs1842
