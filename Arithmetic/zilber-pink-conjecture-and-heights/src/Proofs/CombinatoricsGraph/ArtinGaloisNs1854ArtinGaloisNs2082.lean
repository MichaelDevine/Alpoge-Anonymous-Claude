import Proofs.CoreArithmetic.MatrixLinearNs1876ArtinGaloisExists
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs2232ContNormExists

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876.ArtinGaloisNs1854
open PureShimura Matrix Filter PureShimuraBounds.K PureShimura.MatrixLinearNs806.MatrixLinearNs2232
def ArtinGaloisNs2082 (D : PolynomialRingsNs280) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : IsPolynomialRingsEqPred490 D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x)
theorem log_eventually_lem_8 (D : PolynomialRingsNs280) : ∀ᶠ u in atTop, ArtinGaloisNs2082 D u := by
  obtain ⟨C, C0, h⟩ := norm_exists_lem_224 D.mem
  obtain ⟨K, K0, k⟩ := cont_norm_exists_lem_10 (matrix_linear_mem_lem_2370 D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem combinatorics_graph_eq_lem_3272 {D : PolynomialRingsNs280} {R : ℕ} (h : ArtinGaloisNs818 D R) : MatrixLinearNs1698 (A 150 R) (ArtinGaloisNs2082 D) := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  unfold ArtinGaloisNs2082
  exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 150
theorem combinatorics_graph_eq_lem_1850 {D : PolynomialRingsNs280} {R b : ℕ} (h : ArtinGaloisNs818 D R) (l : A 153 R ≤ b) : MatrixLinearNs2236.IsAbsExistsPred154 D b := by
  obtain ⟨a, c⟩ := (CoreArithmeticNs186.convex_measure_eq_lem_4730 _ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 h.1)).1 _ (combinatorics_graph_eq_lem_3272 h) (log_eventually_lem_8 D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (ArtinGaloisNs2270.ad h.1 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 h.1 ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem combinatorics_graph_eq_lem_5890 : IsCoreArithmeticEqPred2108 := fun _ g _ _ R _ h l => combinatorics_graph_eq_lem_1850 h ((core_arithmetic_le_lem_2526 g (n := 99) (by omega) R).trans l)
end PureShimuraBounds.MatrixLinearNs1876.ArtinGaloisNs1854
