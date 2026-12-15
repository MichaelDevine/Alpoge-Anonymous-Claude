import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
set_option autoImplicit false

noncomputable section
open Matrix

namespace CanonicalHeights.P.CoreArithmeticNs2160

theorem core_arithmetic_le_lem_4654 (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem core_arithmetic_ne_zero_lem_158 {x : ι → Q} (h : x ≠ 0) (e : ℕ) : prod_eq_lem_2 e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem combinatorics_graph_ne_zero_lem_220 {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : sum_iff_lem_44 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem core_arithmetic_ne_zero_lem_678 {x y : ι → Q} (h : ConvexMeasureNs1122 x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem matrix_eq_lem_534 (e : ℕ) (c : Q) (x : ι → Q) : prod_eq_lem_2 e (c • x) = c ^ e • prod_eq_lem_2 e x := by
  funext w
  simp [prod_eq_lem_2, Finset.prod_mul_distrib]

def matrixDef_316 (L : CoreArithmeticNs1810 ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem core_arithmetic_prop_lem_592 (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    prod_eq_lem_2 4 y (Fin.appendEquiv (α := ι) 2 2 u) = sum_iff_lem_44 (prod_eq_lem_2 2 y) (prod_eq_lem_2 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem sum_eq_lem_888 [Fintype ι] (L : CoreArithmeticNs1810 ι) (y : ι → Q) : matrixDef_316 L *ᵥ prod_eq_lem_2 4 y = schemes_curves_eq_lem_2 L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * prod_eq_lem_2 4 y w =
    ∑ u, L p u * sum_iff_lem_44 (prod_eq_lem_2 2 y) (prod_eq_lem_2 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, core_arithmetic_prop_lem_592]

theorem matrix_linear_prop_of_matrix_lem (core_arithmetic_eq_lem_17394 : IsMatrixLinearLePred100) (hk : IsMatrixLinearExistsPred430) (matrixLinearDef_900 : LogStruct6) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : IsAbsNeZeroPred40) (core_arithmetic_eq_lem_23704 : AbsStruct78) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : CoreArithmeticNs1810 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (matrix_linear_eq_lem_2250 : MatrixLinearStruct4 x L) (cut : ∀ y ≠ 0, G *ᵥ prod_eq_lem_2 β y = 0 ↔ ∃ a, ConvexMeasureNs1122 y (x a)) :
    CoreArithmeticNs2110 (ht ∘ x) ∧ ∀ a, ht (x a) ≤ coeff_sum_mem_lem_80 (ht ∘ x) a + absDef_436 3 R * (ht (co L G) + 1) := by
  have h_step_hyp_31366 : ∀ a b, schemes_curves_eq_lem_2 L (x a) (x b) ≠ 0 := fun a b => core_arithmetic_ne_zero_lem_678 (matrix_linear_eq_lem_2250.add a b) (combinatorics_graph_ne_zero_lem_220 (matrix_linear_eq_lem_2250.ne _) (matrix_linear_eq_lem_2250.ne _))
  have h_step_hyp_28838 : ∀ a b, ht (schemes_curves_eq_lem_2 L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (schemes_curves_eq_lem_2 L (x a) (x b)) (x a)).2.1 _ (matrix_linear_eq_lem_2250.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (matrix_linear_eq_lem_2250.ne _) (matrix_linear_eq_lem_2250.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (matrixDef_316 L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (matrixDef_316 L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have polynomial_rings_eq_lem_2624 : R + 65536 ≤ absDef_436 2 R := core_arithmetic_eq_lem_17394.2.1 2 R
  have polynomial_rings_le_lem_24 : 10 * absDef_436 2 R ≤ absDef_436 3 R :=
    (core_arithmetic_le_lem_4654 (absDef_436 2 R) (le_trans (by omega) polynomial_rings_eq_lem_2624)).trans (core_arithmetic_eq_lem_17394.2.2.1 2 R (absDef_436 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, core_arithmetic_eq_lem_15176⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 ι (ι × ι) (Fin β → ι) R 4 β (matrixDef_316 L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [matrix_eq_lem_534, Matrix.mulVec_smul, sum_eq_lem_888] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (h_step_hyp_31366 a a) h2)
  have matrix_linear_eq_lem_10524 : co (matrixDef_316 L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (absDef_436 2 R : ℕ) + (absDef_436 2 R : ℕ) * ht (co (matrixDef_316 L) G) +
      ht (matrixDef_316 L *ᵥ prod_eq_lem_2 4 (x a)) := fun a =>
    matrixLinearDef_900 _ _ _ (x a) (co (matrixDef_316 L) G) (matrixDef_316 L *ᵥ prod_eq_lem_2 4 (x a)) Δ 4 (absDef_436 2 R) (absDef_436 2 R) hΔ matrix_linear_eq_lem_10524
      (by rw [sum_eq_lem_888]; exact h_step_hyp_31366 a a) (lt_of_lt_of_le (by omega) polynomial_rings_eq_lem_2624) fun v =>
        (core_arithmetic_eq_lem_15176 v).2 (x a) (matrix_linear_eq_lem_2250.ne a) ((cut (x a) (matrix_linear_eq_lem_2250.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ a b, ht (schemes_curves_eq_lem_2 L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (sum_iff_lem_44 (prod_eq_lem_2 2 (x a)) (prod_eq_lem_2 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (prod_eq_lem_2 2 (x a)) (prod_eq_lem_2 2 (x b))).2.2.2.1 (core_arithmetic_ne_zero_lem_158 (matrix_linear_eq_lem_2250.ne a) 2) (core_arithmetic_ne_zero_lem_158 (matrix_linear_eq_lem_2250.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have core_arithmetic_eq_lem_23628 : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have h_dvd_hyp_98 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [core_arithmetic_eq_lem_23628, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have h_eq_hyp_32 : ht (schemes_curves_eq_lem_2 L (x a) (x b)) = ht (L *ᵥ sum_iff_lem_44 (prod_eq_lem_2 2 (x a)) (prod_eq_lem_2 2 (x b))) := rfl
    linarith
  generalize absDef_436 3 R = matrix_linear_le_lem_2088 at polynomial_rings_le_lem_24 ⊢
  generalize absDef_436 2 R = t at polynomial_rings_eq_lem_2624 polynomial_rings_le_lem_24 polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_le_hyp_9150 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast polynomial_rings_eq_lem_2624
  have h_step_hyp_38394 : 10 * (t : ℝ) ≤ matrix_linear_le_lem_2088 := by exact_mod_cast polynomial_rings_le_lem_24
  have h_step_hyp_14068 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have diff_on_diff_exists_lem_8 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (matrixDef_316 L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have h_step_hyp_11214 : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have h_step_hyp_35852 : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ matrix_linear_le_lem_2088 * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right h_step_hyp_38394 (by linarith)
  generalize ht (co L G) = H at hH mvpoly_poly_ideal_exists_lem_42 htF h_step_hyp_11214 h_step_hyp_35852 ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := mvpoly_poly_ideal_exists_lem_42 a b
    rw [h_step_hyp_28838] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 a
    rw [sum_eq_lem_888, h_step_hyp_28838, sub_self] at h1
    push_cast at h1
    linarith
  have h_step_hyp_49946 : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_lem_23704 T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨witt_subspace_eq_lem_336, fun a => ?_⟩
  have h1 := (abs_le.1 (core_arithmetic_exists_lem_182 a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end CanonicalHeights.P.CoreArithmeticNs2160

theorem CanonicalHeights.P.core_arithmetic_eq_lem_8388 (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (matrixLinearDef_900 : CanonicalHeights.LogStruct6) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 : CanonicalHeights.IsAbsNeZeroPred40) (core_arithmetic_eq_lem_23704 : CanonicalHeights.AbsStruct78) : CanonicalHeights.IsMatrixLinearLePred122 := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact CanonicalHeights.P.CoreArithmeticNs2160.matrix_linear_prop_of_matrix_lem core_arithmetic_eq_lem_17394 hk matrixLinearDef_900 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 core_arithmetic_eq_lem_23704 x L G m.le.1 e.convexMeasureDef_696 e.cut
