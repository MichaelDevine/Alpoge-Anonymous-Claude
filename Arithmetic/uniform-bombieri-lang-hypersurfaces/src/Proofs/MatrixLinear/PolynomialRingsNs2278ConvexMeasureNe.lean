import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3

noncomputable section

namespace Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs2278

theorem convex_measure_ne_zero_lem_140 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem matrix_linear_prop_of_sum_lem_22 {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    derivDef_2 l y B = ∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * mvpolyPolyMvpolyDef B p.2) := by
  simp only [derivDef_2, Fintype.sum_prod_type]

theorem norm_prop_of_sum_lem_6 {r N Q : ℕ} (y : Fin N → ℂ) (B : Fin r → Fin Q → ℂ) :
    matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef B) = ∑ p : Fin N × (Fin r → Fin Q), ‖y p.1 * mvpolyPolyMvpolyDef B p.2‖ ^ 2 := by
  simp only [matrixNormSumDef, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_sum_le_lem_126 {r N Q : ℕ} (l : Fin N → (Fin r → Fin Q) → ℂ) (y : Fin N → ℂ)
    (B : Fin r → Fin Q → ℂ) :
    ‖derivDef_2 l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ ^ 2) * (matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef B)) := by
  rw [matrix_linear_prop_of_sum_lem_22, norm_prop_of_sum_lem_6]
  calc ‖∑ p : Fin N × (Fin r → Fin Q), l p.1 p.2 * (y p.1 * mvpolyPolyMvpolyDef B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin r → Fin Q), ‖l p.1 p.2‖ * ‖y p.1 * mvpolyPolyMvpolyDef B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem lin_indep_prop_lem_80 (hG : CoreArithmeticStruct482) {r Q : ℕ} {B : Fin r → Space2 Q}
    {α : Fin r → Fin Q} (h : mvpolyPolyMvpolyDef B α ≠ 0) : LinearIndependent ℂ B := by
  obtain ⟨hfac, hli, -⟩ := (hG Q r).1 B
  refine hli.1 ?_
  have hpos : 0 < matrixNormSumDef (mvpolyPolyMvpolyDef B) :=
    lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2)
      (Finset.single_le_sum (f := fun β => ‖mvpolyPolyMvpolyDef B β‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ α))
  rw [← hfac] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

theorem lin_indep_prop_lem_102 (hG : CoreArithmeticStruct482) {r N Q : ℕ}
    {c : Fin N → (Fin r → Fin Q) → ℂ} {y : Space2 N} {B : Fin r → Space2 Q}
    (h : derivDef_2 c y B ≠ 0) : LinearIndependent ℂ B := by
  by_contra hind
  have hz : ∀ α, mvpolyPolyMvpolyDef B α = 0 := fun α =>
    by_contra fun hα => hind (lin_indep_prop_lem_80 hG hα)
  exact h (by simp [derivDef_2, hz])

theorem norm_le_lem_778 (hG : CoreArithmeticStruct482) {n M Q : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin Q) → ℝ) :
    ∃ B' : ℝ, ∀ (y : Space2 (M + 1)) (polynomial_rings_eq_lem_4394 : Fin (n + 1) → Space2 Q) (v : Space2 (n + 1)) (z : ℂ),
      v 0 = 1 → (∀ i, derivDef_2 (c i) y polynomial_rings_eq_lem_4394 = v i * z) →
      (∀ a α, ‖y a * mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394 α‖ ^ 2 ≤ B a α * matrixNormSumDef fun i => v i * z) →
      matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394 ≤ B' * (‖derivDef_2 (c 0) y polynomial_rings_eq_lem_4394‖ ^ 2 * matrixNormSumDef v) ∧
        ‖derivDef_2 (c 0) y polynomial_rings_eq_lem_4394‖ ^ 2 * matrixNormSumDef v ≤ B' * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y polynomial_rings_eq_lem_4394 v z abs_sum_le_lem_246 hc hB
  obtain ⟨hfac, -, -⟩ := (hG Q (n + 1)).1 polynomial_rings_eq_lem_4394
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : derivDef_2 (c 0) y polynomial_rings_eq_lem_4394 = z := by rw [hc 0, abs_sum_le_lem_246, one_mul]
  have h_step_hyp_30824 : matrixNormSumDef (fun i => v i * z) = ‖z‖ ^ 2 * matrixNormSumDef v := by
    simp only [matrixNormSumDef, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) = ((n + 1).factorial : ℝ) * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
    rw [← hfac]; ring
  have hy := convex_measure_ne_zero_lem_140 y
  have h_step_hyp_9926 : 0 ≤ matrixMatrixDef_4 polynomial_rings_eq_lem_4394 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [convex_measure_ne_zero_lem_140 (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394)]
  have hX : 0 ≤ ‖z‖ ^ 2 * matrixNormSumDef v := mul_nonneg (by positivity) (convex_measure_ne_zero_lem_140 v)
  rw [hz]
  constructor
  · have h1 : matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), |B p.1 p.2|) * (‖z‖ ^ 2 * matrixNormSumDef v) := by
      rw [norm_prop_of_sum_lem_6, Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hB p.1 p.2).trans ?_
      rw [h_step_hyp_30824]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hX
    calc matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394 ≤ ((n + 1).factorial : ℝ) * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) :=
          le_mul_of_one_le_left (mul_nonneg hy h_step_hyp_9926) hK
      _ = matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) := hS.symm
      _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
  · have hsum : matrixNormSumDef (fun i => v i * z) = ∑ i, ‖derivDef_2 (c i) y polynomial_rings_eq_lem_4394‖ ^ 2 := by simp only [matrixNormSumDef, hc]
    have h2 : ‖z‖ ^ 2 * matrixNormSumDef v ≤
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
          (matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394)) := by
      rw [← h_step_hyp_30824, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_sum_le_lem_126 (c i) y polynomial_rings_eq_lem_4394
    calc ‖z‖ ^ 2 * matrixNormSumDef v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin Q), ‖c i p.1 p.2‖ ^ 2) *
            ((n + 1).factorial : ℝ)) * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy h_step_hyp_9926)

theorem matrix_linear_exists_of_mvpoly_poly_lem_58 {N R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    (y : Space2 N) {ι : Type} (B : ι → Space2 N) (hB : ∀ a, ∃ c, schemes_curves_prop_lem_8 σ y c = B a) {V : Space2 N}
    (hV : V ∈ Submodule.span ℂ (Set.range B)) : ∃ c, schemes_curves_prop_lem_8 σ y c = V := by
  induction hV using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hB a
  | zero => exact ⟨0, funext fun l => by simp [schemes_curves_prop_lem_8]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hx'
    exact ⟨c + c', funext fun l => by simp [schemes_curves_prop_lem_8, add_mul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, funext fun l => by simp [schemes_curves_prop_lem_8, Finset.mul_sum, mul_assoc]⟩

end Arithmetic2.Hyperbolic.Log2.PolynomialRingsNs2278
