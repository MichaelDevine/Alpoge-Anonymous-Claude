module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs1810NodeCombinatoricsGraph126

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

namespace CombinatoricsGraphNodeNs

section Node

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem coeff_eq_zero_of_poly_lem {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : sum_eq_lem_32 F a IsNormLePred22 = (Polynomial.X - C (polyDef_14 F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (core_arithmetic_eq_lem_24118 F a w IsNormLePred22) = 0) ∧
      PowerSeries.coeff o (core_arithmetic_eq_lem_24118 F a w IsNormLePred22) =
        B.eval (polyDef_14 F a w) / (polyProdDef F).eval (polyDef_14 F a w) ^ (2 * F.MatrixLinearNs1918) := by
  have coeff_ne_zero_of_val_lem := combinatorics_graph_ne_zero_lem_490 F ha hu
  have h_ne_zero_hyp_604 : PowerSeries.constantCoeff (shift (polyDef_14 F a w) (polyProdDef F ^ (2 * F.MatrixLinearNs1918))) =
      (polyProdDef F).eval (polyDef_14 F a w) ^ (2 * F.MatrixLinearNs1918) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1346, eval_pow]
  have h_step_hyp_42156 : IsUnit (shift (polyDef_14 F a w) (polyProdDef F ^ (2 * F.MatrixLinearNs1918))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [h_ne_zero_hyp_604]; exact (pow_ne_zero _ coeff_ne_zero_of_val_lem).isUnit)
  have coreArithmeticDef_2274 : shift (polyDef_14 F a w) (polyProdDef F ^ (2 * F.MatrixLinearNs1918)) * core_arithmetic_eq_lem_24118 F a w IsNormLePred22 =
      PowerSeries.X ^ o * shift (polyDef_14 F a w) B := by
    rw [← matrix_linear_eq_of_supp_lem_32 F ha hu, hB, map_mul, map_pow, poly_eq_lem_186, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ core_arithmetic_eq_lem_24118 F a w IsNormLePred22 := h_step_hyp_42156.dvd_mul_left.1 ⟨_, coreArithmeticDef_2274⟩
  have h2 : shift (polyDef_14 F a w) (polyProdDef F ^ (2 * F.MatrixLinearNs1918)) * G = shift (polyDef_14 F a w) B := by
    rw [hG, mul_left_comm] at coreArithmeticDef_2274
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) coreArithmeticDef_2274
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ coeff_ne_zero_of_val_lem)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, h_ne_zero_hyp_604, polynomial_rings_eq_of_mvpoly_poly_lem_1346] at h3
    rw [← h3, mul_comm]

theorem card_eq_lem_80 (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m = F.coreArithmeticDef_12 c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.coreArithmeticDef_12 c m = F.coreArithmeticDef_12 c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [WittSubspaceNs1028.coreArithmeticDef_12, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem prod_ne_lem {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : sum_eq_lem_32 F a IsNormLePred22 = (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) * q) :
    finPlaceMatrixSumDef F a (F.coreArithmeticDef_12 c n) (n / k) IsNormLePred22 =
      (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
          (F.PolynomialRingsChainNs4 a c m).eval (polyDef_14 F a (F.coreArithmeticDef_12 c n))) /
        (polyProdDef F).eval (polyDef_14 F a (F.coreArithmeticDef_12 c n)) ^ (2 * F.MatrixLinearNs1918) * q.eval (polyDef_14 F a (F.coreArithmeticDef_12 c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m = F.coreArithmeticDef_12 c n), F.PolynomialRingsChainNs4 a c m =
      (C (a : ℚ) * (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n)))) ^ (n / k) := by
    rw [← card_eq_lem_80 F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [poly_eq_lem_116 F ha, (Finset.mem_filter.1 hm).2]
  have hB : sum_eq_lem_32 F a IsNormLePred22 = (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
        F.PolynomialRingsChainNs4 a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.coreArithmeticDef_12 c m = F.coreArithmeticDef_12 c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (coeff_eq_zero_of_poly_lem F ha (hu _) IsNormLePred22 hB).2
  rw [coeff_eq_lem_408 F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem coeff_eq_of_nat_deg_lem_6 {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    mvpolyPolyCoeffDef_48 (fun i : Fin e => q.coeff i) = q := by
  rw [mvpolyPolyCoeffDef_48, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end CombinatoricsGraphNodeNs

namespace WittSubspaceNs1028

open CombinatoricsGraphNodeNs

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem abs_prod_ne_lem {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.MatrixLinearNs1918))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
            |((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ)| ^ (-((2 * F.MatrixLinearNs1918 : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.MatrixLinearNs1918) - n) → ℚ) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ),
        (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a).mulVec IsNormLePred22 =
            (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))).mulVec f →
          (∀ m : Fin (k * (2 * F.MatrixLinearNs1918)), (m : ℕ) < n → (F.core_arithmetic_prop_of_matrix_log_lem a c).mulVec IsNormLePred22 m = 0) ∧
            (F.core_arithmetic_prop_of_matrix_log_lem a c).mulVec IsNormLePred22 n = lam * (matrixDef_770 (F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n)) (k * (2 * F.MatrixLinearNs1918) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
        ((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ) ^ (-((2 * F.MatrixLinearNs1918 : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f IsNormLePred22 hf
  have hP : sum_eq_lem_32 F a IsNormLePred22 = (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) * mvpolyPolyCoeffDef_48 f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.MatrixLinearNs1918)
    · have := congrFun hf ⟨r, hr⟩
      rwa [coeff_eq_lem_816, coeff_eq_lem_994] at this
    · have h1 := nat_deg_lt_lem_18 F a IsNormLePred22
      have h2 := coeff_deg_nat_deg_eq_zero_lem_2 (by omega : 1 ≤ k * (2 * F.MatrixLinearNs1918) - n) f
      have h3 := nat_deg_prod_mem_lem F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [combinatorics_graph_eq_lem_2424]
    have h_exists_hyp_268 : sum_eq_lem_32 F a IsNormLePred22 = (∏ i ∈ Finset.range (m : ℕ), F.PolynomialRingsChainNs4 a c i) *
        (F.PolynomialRingsChainNs4 a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.PolynomialRingsChainNs4 a c i) * mvpolyPolyCoeffDef_48 f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [prod_ne_lem F ha' hu c IsNormLePred22 (m : ℕ) _ h_exists_hyp_268]
    simp [combinatorics_graph_eq_lem_2670 F ha']
  · rw [combinatorics_graph_eq_lem_2424, prod_ne_lem F ha' hu c IsNormLePred22 n _ hP]
    have matrix_linear_exists_lem_288 : F.coreArithmeticDef_2900 a (F.coreArithmeticDef_12 c n) =
        ((((a : ℤ) * F.node (F.coreArithmeticDef_12 c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.coreArithmeticDef_12 c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        polyDef_14 F a (F.coreArithmeticDef_12 c n) := by
      simp only [polyDef_14]
      push_cast
      field_simp
    rw [matrix_linear_exists_lem_288, combinatorics_graph_eq_lem_4852 (by push_cast; exact ha'), hs, prod_eq_lem_412 F ha']
    have hU : ∏ v, ((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.coreArithmeticDef_12 c m = F.coreArithmeticDef_12 c n)
      simp only [← ne_eq] at this
      rw [card_eq_lem_80, Finset.card_range] at this
      omega
    have h_step_hyp_9506 : ∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
        (F.PolynomialRingsChainNs4 a c m).eval (polyDef_14 F a (F.coreArithmeticDef_12 c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n),
            ((F.node (F.coreArithmeticDef_12 c n) - F.node (F.coreArithmeticDef_12 c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [combinatorics_graph_eq_lem_2670 F ha']; push_cast; ring
    have log_height_le_lem_26 : ∏ v, ((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.coreArithmeticDef_12 c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.MatrixLinearNs1918) := n.isLt
    have h_step_hyp_7150 : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have deriv_coeff_nat_deg_le_lem_6 : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.MatrixLinearNs1918) /
          (a : ℚ) ^ (k * (2 * F.MatrixLinearNs1918) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [h_step_hyp_9506, log_height_le_lem_26, Finset.prod_zpow, deriv_coeff_nat_deg_le_lem_6, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem prod_mem_lem_372 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.MatrixLinearNs1918)) (IsNormLePred22 : Fin (2 * F.MatrixLinearNs1918) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.MatrixLinearNs1918)), (m : ℕ) < n → (F.core_arithmetic_prop_of_matrix_log_lem a c).mulVec IsNormLePred22 m = 0) :
    ∃ f : Fin (k * (2 * F.MatrixLinearNs1918) - n) → ℚ, (matrixMatrixDef_262 ℚ F.MatrixLinearNs16 * F.PolynomialRingsNs64 a).mulVec IsNormLePred22 =
      (matrixCoeffDef_6 (∏ m ∈ Finset.range n, F.PolynomialRingsChainNs4 a c m) (k * (2 * F.MatrixLinearNs1918) - n) (k * (2 * F.MatrixLinearNs1918))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], sum_eq_lem_32 F a IsNormLePred22 = (∏ m ∈ Finset.range n', F.PolynomialRingsChainNs4 a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨sum_eq_lem_32 F a IsNormLePred22, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [combinatorics_graph_eq_lem_2424, prod_ne_lem F ha' hu c IsNormLePred22 n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.coreArithmeticDef_12 c m ≠ F.coreArithmeticDef_12 c n'),
          (F.PolynomialRingsChainNs4 a c m).eval (polyDef_14 F a (F.coreArithmeticDef_12 c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [combinatorics_graph_eq_lem_2670 F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have polynomial_rings_eq_lem_1442 : q.IsRoot (polyDef_14 F a (F.coreArithmeticDef_12 c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (combinatorics_graph_ne_zero_lem_490 F ha' (hu _))))
        · exact h1
      have log_height_le_lem_26 := mul_divByMonic_eq_iff_isRoot.2 polynomial_rings_eq_lem_1442
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, poly_eq_lem_116 F ha']
      conv_lhs => rw [← log_height_le_lem_26]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (polyDef_14 F a (F.coreArithmeticDef_12 c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [coeff_eq_lem_816, hq, polynomial_rings_eq_lem_1442, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have IsPolyCoeffNatDegLePred6 : q.natDegree < k * (2 * F.MatrixLinearNs1918) - n := by
      have h1 := nat_deg_lt_lem_18 F a IsNormLePred22
      rw [hq, natDegree_mul (prod_ne_zero_lem_16 F ha' c n) polynomial_rings_eq_lem_1442, nat_deg_prod_mem_lem F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [coeff_eq_lem_816, coeff_eq_lem_994, coeff_eq_of_nat_deg_lem_6 IsPolyCoeffNatDegLePred6, hq]

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
