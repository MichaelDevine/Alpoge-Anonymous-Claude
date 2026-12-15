import Proofs.SchemesCurves.HyperbolicHyperbolicFinite

noncomputable section

namespace Arithmetic2.Hyperbolic.PolynomialRingsNs2278

open Arithmetic2.Hyperbolic

theorem sum_le_lem_350 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem matrix_linear_prop_of_sum_lem_22 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    derivDef_2 l y B = ∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * mvpolyPolyMvpolyDef B p.2) := by
  simp only [derivDef_2, Fintype.sum_prod_type]

theorem norm_prop_of_sum_lem_6 {k N : ℕ} (y : Fin N → ℂ) (B : Fin k → Fin N → ℂ) :
    matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef B) = ∑ p : Fin N × (Fin k → Fin N), ‖y p.1 * mvpolyPolyMvpolyDef B p.2‖ ^ 2 := by
  simp only [matrixNormSumDef, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem norm_sum_le_lem_126 {k N : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : Fin N → ℂ)
    (B : Fin k → Fin N → ℂ) :
    ‖derivDef_2 l y B‖ ^ 2 ≤
      (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ ^ 2) * (matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef B)) := by
  rw [matrix_linear_prop_of_sum_lem_22, norm_prop_of_sum_lem_6]
  calc ‖∑ p : Fin N × (Fin k → Fin N), l p.1 p.2 * (y p.1 * mvpolyPolyMvpolyDef B p.2)‖ ^ 2
      ≤ (∑ p : Fin N × (Fin k → Fin N), ‖l p.1 p.2‖ * ‖y p.1 * mvpolyPolyMvpolyDef B p.2‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem lin_indep_prop_lem_102 (hG : CoreArithmeticStruct482) {n M : ℕ}
    {c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ} {y : Space2 (M + 1)}
    {polynomial_rings_eq_lem_4394 : Fin (n + 1) → Space2 (M + 1)}
    (h : derivDef_2 c y polynomial_rings_eq_lem_4394 ≠ 0) : LinearIndependent ℂ polynomial_rings_eq_lem_4394 := by
  obtain ⟨hfac, hli, -⟩ := (hG (M + 1) (n + 1)).1 polynomial_rings_eq_lem_4394
  by_contra hind
  have hg : matrixMatrixDef_4 polynomial_rings_eq_lem_4394 ≤ 0 := not_lt.mp fun h' => hind (hli.mp h')
  have hm : matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) = 0 := by
    refine le_antisymm ?_ (sum_le_lem_350 _)
    rw [← hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hg
  have hz : ∀ α, mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394 α = 0 := by
    intro α
    unfold matrixNormSumDef at hm
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hm α
      (Finset.mem_univ _)
    simpa using this
  exact h (by simp [derivDef_2, hz])

theorem norm_le_lem_778 (hG : CoreArithmeticStruct482) {n M : ℕ}
    (c : Fin (n + 1) → Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℂ)
    (B : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → ℝ) :
    ∃ B' : ℝ, ∀ (y : Space2 (M + 1)) (polynomial_rings_eq_lem_4394 : Fin (n + 1) → Space2 (M + 1)) (v : Space2 (n + 1))
      (z : ℂ),
      v 0 = 1 → (∀ i, derivDef_2 (c i) y polynomial_rings_eq_lem_4394 = v i * z) →
      (∀ a α, ‖y a * mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394 α‖ ^ 2 ≤ B a α * matrixNormSumDef fun i => v i * z) →
      matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394 ≤ B' * (‖derivDef_2 (c 0) y polynomial_rings_eq_lem_4394‖ ^ 2 * matrixNormSumDef v) ∧
        ‖derivDef_2 (c 0) y polynomial_rings_eq_lem_4394‖ ^ 2 * matrixNormSumDef v ≤ B' * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
  refine ⟨max (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|)
    ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2) *
      ((n + 1).factorial : ℝ)), ?_⟩
  intro y polynomial_rings_eq_lem_4394 v z abs_sum_le_lem_246 hc hB
  obtain ⟨hfac, -, -⟩ := (hG (M + 1) (n + 1)).1 polynomial_rings_eq_lem_4394
  have hK : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hz : derivDef_2 (c 0) y polynomial_rings_eq_lem_4394 = z := by rw [hc 0, abs_sum_le_lem_246, one_mul]
  have h_step_hyp_30824 : matrixNormSumDef (fun i => v i * z) = ‖z‖ ^ 2 * matrixNormSumDef v := by
    simp only [matrixNormSumDef, norm_mul, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hS : matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) = ((n + 1).factorial : ℝ) * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
    rw [← hfac]; ring
  have hy := sum_le_lem_350 y
  have h_step_hyp_9926 : 0 ≤ matrixMatrixDef_4 polynomial_rings_eq_lem_4394 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ))
      (not_le.mp hneg)
    rw [hfac] at this
    linarith [sum_le_lem_350 (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394)]
  have hX : 0 ≤ ‖z‖ ^ 2 * matrixNormSumDef v := mul_nonneg (by positivity) (sum_le_lem_350 v)
  rw [hz]
  constructor
  · have h1 : matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394) ≤
        (∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), |B p.1 p.2|) * (‖z‖ ^ 2 * matrixNormSumDef v) := by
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
        (∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖ ^ 2)      *
          (matrixNormSumDef y * matrixNormSumDef (mvpolyPolyMvpolyDef polynomial_rings_eq_lem_4394)) := by
      rw [← h_step_hyp_30824, hsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => norm_sum_le_lem_126 (c i) y polynomial_rings_eq_lem_4394
    calc ‖z‖ ^ 2 * matrixNormSumDef v ≤ _ := h2
      _ = ((∑ i, ∑ p : Fin (M + 1) × (Fin (n + 1) → Fin (M + 1)), ‖c i p.1 p.2‖        ^ 2) *
            ((n + 1).factorial : ℝ)) * (matrixNormSumDef y * matrixMatrixDef_4 polynomial_rings_eq_lem_4394) := by
          rw [hS]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hy h_step_hyp_9926)

end Arithmetic2.Hyperbolic.PolynomialRingsNs2278
