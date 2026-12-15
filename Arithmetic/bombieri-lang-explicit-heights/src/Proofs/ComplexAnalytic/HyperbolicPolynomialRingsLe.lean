import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic2.Hyperbolic

variable {n : ℕ}

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ matrixNormSumDef v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_le_lem_32 (ξ : Space2 n) (j : Fin n) : ‖ξ j‖ ≤ 1 + matrixNormSumDef ξ := by
  have h : ‖ξ j‖ ^ 2 ≤ matrixNormSumDef ξ :=
    Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

private lemma mvpoly_poly_tot_deg_le_lem_186 (P : MvPolynomial (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ξ : Space2 n, ‖MvPolynomial.eval ξ P‖ ≤ c * (1 + matrixNormSumDef ξ) ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h1 : 1 ≤ 1 + matrixNormSumDef ξ := le_add_of_nonneg_right (polynomial_rings_le_lem_1180 ξ)
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  gcongr
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + matrixNormSumDef ξ) ^ d i :=
        by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lem_32 ξ i) _
    _ = (1 + matrixNormSumDef ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + matrixNormSumDef ξ) ^ P.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

private lemma complex_analytic_eq_of_mvpoly_poly_lem_28 (c : ℂ) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space2 n × ℂ) :
    abelianHeightsDef_36 (c • S) p = c * abelianHeightsDef_36 S p := by
  have : c • S = Polynomial.C (MvPolynomial.C c) * S := by
    ext1 d
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul, MvPolynomial.smul_eq_C_mul]
  rw [this, abelianHeightsDef_36, abelianHeightsDef_36, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]

private lemma sum_eq_of_mvpoly_poly_lem_76 {k : ℕ} (c : Fin k → ℂ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ))
    (p : Space2 n × ℂ) : abelianHeightsDef_36 (∑ i, c i • S i) p = ∑ i, c i * abelianHeightsDef_36 (S i) p := by
  rw [abelianHeightsDef_36, Polynomial.eval₂_finsetSum]
  exact Finset.sum_congr rfl fun i _ => complex_analytic_eq_of_mvpoly_poly_lem_28 (c i) (S i) p

private lemma complex_analytic_le_of_mvpoly_poly_lem (Z : CombinatoricsGraphNs30 n) {N e : ℕ}
    {X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)} (hX : X 0 = Polynomial.C (Z.matrix_linear_eq_lem_10600 ^ e))
    {p : Space2 n × ℂ} (hp : p ∈ Z.matrix_linear_nonempty_lem_12) : 1 ≤ matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) := by
  have h0 : Z.artin_galois_eq_lem_56 X e p 0 = 1 := by
    rw [CombinatoricsGraphNs30.artin_galois_eq_lem_56, hX, abelianHeightsDef_36, Polynomial.eval₂_C, map_pow]
    exact div_self (pow_ne_zero _ hp.2)
  have := Finset.single_le_sum (f := fun i => ‖Z.artin_galois_eq_lem_56 X e p i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ 0)
  simpa [matrixNormSumDef, h0] using this

theorem complex_analytic_eq_lem_1026 : IsCoreArithmeticEqPred566 := by
  intro h_step_hyp_21988 h_step_hyp_44320 h_step_hyp_48814 n N e b Z X w a A hn ha h_step_hyp_61424 hw h_val_hyp_170 C
  obtain ⟨a₀, ha₀⟩ := h_step_hyp_21988 n Z w hn hw
  obtain ⟨τ, hτ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := ha₀ C
  obtain ⟨e₀, he₀⟩ := h_step_hyp_48814 n Z
  obtain ⟨E, E', hE⟩ := h_step_hyp_44320 n N e a₀ Z X h_step_hyp_61424
  obtain ⟨c, -, hc⟩ := mvpoly_poly_tot_deg_le_lem_186 (Z.matrix_linear_eq_lem_10600 ^ e₀)
  set D := (Z.matrix_linear_eq_lem_10600 ^ e₀).totalDegree
  refine ⟨τ, hτ, E' + 2 * D, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm
  obtain ⟨k, h, hk, hh, hind⟩ := hm
  set j := ⌈(m : ℝ) * (a + τ)⌉₊
  have key : ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) ℂ), S.natDegree < Z.eqn.natDegree ∧
      (∀ p ∈ Z.matrix_linear_nonempty_lem_12, abelianHeightsDef_36 S p =
        MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e₀ * (MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h i p)) ∧
      ∃ B : ℝ, ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ‖abelianHeightsDef_36 S p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) ≤
        B * (1 + matrixNormSumDef p.1) ^ (j + (E' + 2 * D)) := by
    intro i
    obtain ⟨h_step_hyp_59684, hsq⟩ := hh i
    obtain ⟨B, hB⟩ := hE (h i) (fun p => m * w p + τ * m * Real.log (1 + matrixNormSumDef p.1)) (b * m) j
      (m * A) h_step_hyp_59684 hsq (fun p hp => by
        have hL : 0 ≤ Real.log (1 + matrixNormSumDef p.1) := Real.log_nonneg (by linarith [polynomial_rings_le_lem_1180 p.1])
        have h1 := mul_le_mul_of_nonneg_left (h_val_hyp_170 p hp) (Nat.cast_nonneg (α := ℝ) m)
        have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m : ℝ) * (a + τ))) hL
        push_cast
        nlinarith [h1, h2])
    have hDE : Z.IsDiffOnDiffEqPred fun p => MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h i p := by
      intro U t ht
      exact (((AnalyticOnNhd.eval_mvPolynomial Z.matrix_linear_eq_lem_10600).differentiableOn.mono (subset_univ U)).pow
        E).mul (h_step_hyp_59684 U t ht)
    obtain ⟨S, h_mem_hyp_3994, hS⟩ := he₀ _ hDE ⟨max B 0 + 1, j + E', fun p hp => by
      have hR : 1 ≤ matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) := one_le_pow₀ (complex_analytic_le_of_mvpoly_poly_lem Z h_step_hyp_61424 hp)
      have hP : 1 ≤ (1 + matrixNormSumDef p.1) ^ (j + E') :=
        one_le_pow₀ (le_add_of_nonneg_right (polynomial_rings_le_lem_1180 p.1))
      have h_eq_hyp_7758 := hB p hp
      set x := ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h i p‖
      have hx : x ^ 2 ≤ max B 0 * (1 + matrixNormSumDef p.1) ^ (j + E') := by
        calc x ^ 2 ≤ x ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) := le_mul_of_one_le_right (sq_nonneg _) hR
          _ ≤ B * (1 + matrixNormSumDef p.1) ^ (j + E') := h_eq_hyp_7758
          _ ≤ max B 0 * (1 + matrixNormSumDef p.1) ^ (j + E') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      nlinarith [sq_nonneg (x - 1)]⟩
    refine ⟨S, h_mem_hyp_3994, hS, c ^ 2 * max B 0, fun p hp => ?_⟩
    have h_eq_hyp_7758 := hB p hp
    have hcp := hc p.1
    rw [map_pow] at hcp
    have hR : 0 ≤ matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m) := pow_nonneg (polynomial_rings_le_lem_1180 _) _
    have hQ : 0 ≤ (1 + matrixNormSumDef p.1) := by linarith [polynomial_rings_le_lem_1180 p.1]
    rw [hS p hp, norm_mul, mul_pow, mul_assoc]
    calc ‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e₀‖ ^ 2 *
          (‖MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E * h i p‖ ^ 2 * matrixNormSumDef (Z.artin_galois_eq_lem_56 X e p) ^ (b * m))
        ≤ (c * (1 + matrixNormSumDef p.1) ^ D) ^ 2 * (max B 0 * (1 + matrixNormSumDef p.1) ^ (j + E')) := by
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcp 2)
            (h_eq_hyp_7758.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (by positivity) (by positivity)
      _ = c ^ 2 * max B 0 * (1 + matrixNormSumDef p.1) ^ (j + (E' + 2 * D)) := by ring
  choose S h_mem_hyp_3994 h_step_hyp_14160 h_step_hyp_19590 using key
  refine ⟨k, S, hk, ?_, fun i => ⟨h_mem_hyp_3994 i, h_step_hyp_19590 i⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have witt_subspace_eq_zero_lem_174 : ∀ p ∈ Z.matrix_linear_nonempty_lem_12, ∑ i, g i * h i p = 0 := by
    intro p hp
    have h0 := congrArg (fun T => abelianHeightsDef_36 T p) hg
    simp only [sum_eq_of_mvpoly_poly_lem_76] at h0
    have hz : abelianHeightsDef_36 (0 : Polynomial (MvPolynomial (Fin n) ℂ)) p = 0 := by
      simp [abelianHeightsDef_36]
    rw [hz] at h0
    have hΔ : MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e₀ * MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.2) (pow_ne_zero _ hp.2)
    have : MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ e₀ * MvPolynomial.eval p.1 Z.matrix_linear_eq_lem_10600 ^ E *
        ∑ i, g i * h i p = 0 := by
      rw [Finset.mul_sum, ← h0]
      exact Finset.sum_congr rfl fun i _ => by rw [h_step_hyp_14160 i p hp]; ring
    exact (mul_eq_zero.mp this).resolve_left hΔ
  intro i
  exact congrFun (hind g witt_subspace_eq_zero_lem_174) i

end Arithmetic2.Hyperbolic
