import Proofs.WittSubspace.HCoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.W.PolynomialRingsNs1122.H
open MvPolynomial Matrix
variable {A κ : Type} [Fintype κ] {Y : Set A} {a : A → ℂ} {b : A → κ → ℂ} {k e Δ Q : ℕ} {B : ℝ}
theorem polynomial_rings_eq_lem_768 : PureShimura.MatrixLinearNs1846.MatrixLinearNs362 := by
  refine fun e => ⟨((e + 1) ^ (e + 1) + 3) * (2 * e + 10 + 2), fun A κ _ Y a b k Δ B abs_ne_zero_lem_140 hB h ⟨I, hI⟩ hi => ?_⟩
  obtain ⟨M, n, H, m1, n1, n0, h1, h2, h3, h4⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 h.core_arithmetic_eq_lem_15082 I hI hi
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  generalize hδ : (e + 1) * (Δ * (e + 1) ^ e) = δ at m1
  have d0 : n ≤ δ := n1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  have d1 : δ + 1 ≤ (Δ + k + 2) ^ (E + 1) := by
    have : E < (Δ + k + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : (δ + 1) * (k + 2) ≤ (Δ + k + 2) ^ (E + 3) :=
    (Nat.mul_le_mul d1 (by omega : k + 2 ≤ Δ + k + 2)).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have d3 : n * k + n + 1 ≤ (δ + 1) * (k + 2) := by nlinarith [Nat.mul_le_mul_right k d0]
  obtain ⟨d, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198, G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := small h hB M n H (Fintype.card κ * (2 * (δ + 1))) (by positivity) (fun j => by
    rw [Real.exp_nat_mul]
    refine le_trans (by exact_mod_cast m1 j) (pow_le_pow_left₀ (a := 2 * ((δ : ℝ) + 1)) (by positivity) ?_ _)
    linarith [Real.add_one_le_exp (2 * ((δ : ℝ) + 1))])
    (le_trans (by omega) (d2.trans (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))))) n0 h1 h2 h3 h4 _ le_rfl
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have CoreArithmeticNs646 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  rw [pow_mul]
  have abelianHeightsDef_260 : (Δ + k + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) :=
    le_self_pow₀ (by linarith) (by omega)
  have complexAnalyticDef_38 : ∀ x : ℕ, x ≤ (δ + 1) * (k + 2) → (x : ℝ) ≤ (Δ + k + Fintype.card κ + B + 2) ^ (E + 3) := fun x hx =>
    le_trans (by exact_mod_cast hx.trans d2) (pow_le_pow_left₀ (a := (Δ + k + 2 : ℝ)) (by positivity) (by linarith) _)
  generalize (Δ + k + Fintype.card κ + B + 2 : ℝ) ^ (E + 3) = W at abelianHeightsDef_260 complexAnalyticDef_38 ⊢
  obtain ⟨r1, r2⟩ := abelian_heights_le_lem_14 W ((n * k + n + 1) ^ (e + 2) : ℕ) (n * k + n : ℕ) n k B (Fintype.card κ * (2 * (δ + 1))) e (by linarith)
    (by positivity) hB (by positivity) (by positivity) (by exact_mod_cast n0) linear_recurrence_eq_lem_476
    (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (complexAnalyticDef_38 _ d3) _) (complexAnalyticDef_38 _ (by omega)) (complexAnalyticDef_38 _ (by omega))
    (by linarith) (by linarith) (by
      rw [sq]
      exact mul_le_mul (by linarith) (by exact_mod_cast complexAnalyticDef_38 (2 * (δ + 1)) (by nlinarith)) (by positivity) (by linarith))
  have u : ∀ i ≤ 2 * e + 10, W ^ i ≤ W ^ (2 * e + 10) := fun i => pow_le_pow_right₀ (by linarith)
  have u0 : 2 ≤ W := by linarith
  have u1 := u 1 (by omega)
  have core_arithmetic_eq_lem_20322 := (pow_le_pow_left₀ (by positivity) (complexAnalyticDef_38 _ d3) (e + 2)).trans (u _ (by omega))
  have wittMvpolyPolyDef_84 := complexAnalyticDef_38 n (by omega)
  have u4 : 4 * W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by
    rw [pow_add W (2 * e + 10) 2, mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ W ^ 2 by nlinarith) (by positivity)
  rw [pow_one] at u1
  have h_lt_hyp_1872 : W ^ (2 * e + 10) ≤ W ^ (2 * e + 10 + 2) := by linarith
  exact ⟨d, core_arithmetic_le_lem_3474, MatrixLinearNs1846.P.mono combinatorics_graph_eq_lem_3330 (r1.trans h_lt_hyp_1872), matrix_linear_prop_of_mvpoly_poly_lem_2 abs_ne_zero_lem_140 (matrix_linear_le_lem_2452 matrix_eq_zero_lem_198 (r2.trans h_lt_hyp_1872)) h1 h2 g1 core_arithmetic_le_lem_3474 g2 (fun μ => MatrixLinearNs1846.P.mono (coreArithmeticDef_2204 μ) r1) artin_galois_eq_lem_10278
    (by linarith) (by linarith)⟩
end PureShimura.W.PolynomialRingsNs1122.H
