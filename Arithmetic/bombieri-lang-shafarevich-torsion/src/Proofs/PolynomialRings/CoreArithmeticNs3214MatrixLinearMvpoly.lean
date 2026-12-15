import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff

set_option autoImplicit false
noncomputable section

open MvPolynomial Filter Topology Matrix

namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace ArtinGaloisNs2390
variable {n d : ℕ} {Φ : ℕ → MatrixLinearNs2040 n} {F : MatrixLinearNs2040 n}

theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (h0 : IsTendstoCoeffNormIffPred) (h : IsTendstoCoeffEventuallyPred d atTop Φ F) (ℓ : MatrixLinearNs2040 n →ₗ[ℂ] ℂ) :
    Tendsto (fun k => ℓ (Φ k)) atTop (𝓝 (ℓ F)) := by
  obtain ⟨s, -, hs⟩ := (h0 n d).2.1
  have e : ∀ P : MatrixLinearNs2040 n, P.IsHomogeneous d → ∑ α ∈ s, P.coeff α * ℓ (monomial α 1) = ℓ P := fun P hP => by
    rw [congrArg ℓ (hs P hP).1]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [← e F h.1]
  exact (tendsto_finsetSum s fun α _ => (h.2.2 α).mul_const _).congr' (h.2.1.mono fun k hk => e _ hk)

theorem core_arithmetic_lt_lem_330 (h0 : IsTendstoCoeffNormIffPred) (h : IsTendstoCoeffEventuallyPred d atTop Φ F) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ k in atTop, ∀ i j, ‖eval (Pi.single j 1 : Fin n → ℂ) (pderiv i (Φ k))‖ ≤ B := by
  have t : Tendsto (fun k (q : Fin n × Fin n) => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) atTop
      (𝓝 fun q => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 F)) :=
    tendsto_pi_nhds.2 fun q => matrix_linear_prop_of_mvpoly_poly_lem_16 h0 h
      ((aeval (Pi.single q.2 1 : Fin n → ℂ) : MatrixLinearNs2040 n →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (pderiv q.1 : Derivation ℂ (MatrixLinearNs2040 n) (MatrixLinearNs2040 n)).toLinearMap)
  exact ⟨_, (norm_nonneg _).trans (lt_add_one _).le, (t.norm.eventually (eventually_le_nhds (lt_add_one _))).mono
    fun k hk i j => (norm_le_pi_norm
      (fun q : Fin n × Fin n => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) (i, j)).trans hk⟩

theorem low (h0 : IsTendstoCoeffNormIffPred) (h3 : IsDerivNormExistsPred2) (d1 : 1 ≤ d) (hF : IsSmoothForm F) (h : IsTendstoCoeffEventuallyPred d atTop Φ F) :
    ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x : Fin n → ℂ,
      ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (Φ k))‖ * ‖x‖ := by
  obtain ⟨δ, δ0, ε, ε0, hh⟩ := h3 n d F d1 ⟨h.1, hF⟩
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [h.2.1, (((h0 n d).2.2.1 ℕ atTop Φ F h.1 h.2.1).1 h).eventually (eventually_lt_nhds δ0)] with k h1 h2
  have h4 := (hh (Φ k - F) (h1.sub h.1) h2).2
  rwa [add_sub_cancel] at h4

theorem sum_eq_lem_20 (h5 : MvpolyPolyMatrixStruct4) (d2 : 2 ≤ d) {g h : Matrix (Fin n) (Fin n) ℂ} (hg : h * g = 1) {Q : MatrixLinearNs2040 n} {ε B b : ℝ}
    (ε0 : 0 < ε) (constantZero : 0 ≤ B) (matrix_linear_eq_lem_4104 : 0 ≤ b)
    (lo : ∀ x : Fin n → ℂ, ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (subst h Q))‖ * ‖x‖)
    (up : ∀ i j, ‖eval (Pi.single j 1 : Fin n → ℂ) (pderiv i Q)‖ ≤ B) (hb : ∀ i j, ‖h i j‖ ≤ b) (i j : Fin n) :
    ε * ‖g i j‖ ^ (d - 1) ≤ n * B * b := by
  obtain ⟨y, hy, e⟩ : ∃ y : Fin n → ℂ, h *ᵥ y = Pi.single j 1 ∧ y i = g i j :=
    ⟨g *ᵥ Pi.single j 1, by rw [Matrix.mulVec_mulVec, hg, Matrix.one_mulVec],
      by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have p0 : 0 ≤ (n : ℝ) * B * b := by positivity
  have h1 : ‖fun l => eval y (pderiv l (subst h Q))‖ ≤ n * B * b := (pi_norm_le_iff_of_nonneg p0).2 fun l => by
    rw [(h5 ℂ n d h h Q).2.2.2.2.1 l, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * b) fun m _ => ?_).trans_eq ?_)
    · rw [smul_eval, (h5 ℂ n d h h (pderiv m Q)).2.2.2.2.2.1 y, hy, norm_mul, mul_comm]
      exact mul_le_mul (up m j) (hb m l) (norm_nonneg _) constantZero
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h2 : ‖g i j‖ ≤ ‖y‖ := by
    rw [← e]
    exact norm_le_pi_norm y i
  have h3 : ε * ‖y‖ ^ (d - 1) ≤ n * B * b := by
    by_cases sumDef_200 : ‖y‖ = 0
    · rw [sumDef_200, zero_pow (by omega), mul_zero]
      exact p0
    · exact (le_of_mul_le_mul_right (lo y) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm sumDef_200))).trans h1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) ε0.le).trans h3

theorem abelian_heights_le_lem_14 {ε C b z : ℝ} (ε0 : 0 < ε) (d3 : 3 ≤ d) (mvpoly_poly_eq_lem_1986 : 1 < b) (hb : C / ε < b) (h : ε * z ^ (d - 1) ≤ C * b) : z < b := by
  by_contra hz
  have matrix_linear_eq_lem_4104 : 0 < b := by linarith
  have h1 : b ^ 2 ≤ z ^ (d - 1) :=
    (pow_le_pow_right₀ mvpoly_poly_eq_lem_1986.le (by omega)).trans (pow_le_pow_left₀ matrix_linear_eq_lem_4104.le (not_lt.1 hz) _)
  rw [div_lt_iff₀ ε0] at hb
  have h2 := mul_le_mul_of_nonneg_left h1 ε0.le
  have h3 := mul_lt_mul_of_pos_right hb matrix_linear_eq_lem_4104
  generalize z ^ (d - 1) = w at h h2
  linarith

theorem core_arithmetic_prop_lem_12 {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : IsTendstoCoeffEventuallyPred d atTop Φ F) : IsTendstoCoeffEventuallyPred d atTop (fun k => Φ (φ k)) F :=
  ⟨h.1, hφ.tendsto_atTop.eventually h.2.1, fun α => (h.2.2 α).comp hφ.tendsto_atTop⟩

theorem artin_galois_exists_of_abs_lem (h0 : IsTendstoCoeffNormIffPred) (h3 : IsDerivNormExistsPred2) (h5 : MvpolyPolyMatrixStruct4) (core_arithmetic_eq_lem_23628 : IsMatrixTendstoEqPred2) : IsPolynomialRingsPropPred2 := by
  intro n d Φ g F G d3 hF hG artinGaloisDef_74 tendstoDef_4
  obtain ⟨B, constantZero, polynomial_rings_eq_lem_4016⟩ := core_arithmetic_lt_lem_330 h0 artinGaloisDef_74
  obtain ⟨B', h_le_hyp_9050, bG⟩ := core_arithmetic_lt_lem_330 h0 tendstoDef_4
  obtain ⟨ε, ε0, lF⟩ := low h0 h3 (by omega) hF artinGaloisDef_74
  obtain ⟨ε', h_step_hyp_7060, prop_fld_1360⟩ := low h0 h3 (by omega) hG tendstoDef_4
  obtain ⟨x, hx⟩ : ∃ x : ℕ → (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ),
      x = fun k => (fun i j => (g k).val i j, fun i j => (g k).inv i j) := ⟨_, rfl⟩
  have ev : ∀ᶠ k in atTop, x k ∈ Metric.closedBall 0 (max 1 (max (n * B' / ε) (n * B / ε'))) := by
    filter_upwards [polynomial_rings_eq_lem_4016, bG, lF, prop_fld_1360] with k a1 a2 a3 polynomial_rings_le_lem_1128
    rw [mem_closedBall_zero_iff]
    by_contra c
    obtain ⟨c1, c2⟩ := max_lt_iff.1 (not_le.1 c)
    obtain ⟨c2, matrix_linear_eq_lem_12938⟩ := max_lt_iff.1 c2
    have matrix_linear_eq_lem_4104 : 0 < ‖x k‖ := zero_lt_one.trans c1
    have x1 : ∀ i j, (x k).1 i j = (g k).val i j := fun i j => by rw [hx]
    have core_arithmetic_le_lem_5742 : ∀ i j, (x k).2 i j = (g k).inv i j := fun i j => by rw [hx]
    have u1 : ∀ i j, ‖(g k).val i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← x1]
      exact ((norm_le_pi_norm ((x k).1 i) j).trans (norm_le_pi_norm (x k).1 i)).trans (norm_fst_le (x k))
    have core_arithmetic_eq_lem_20322 : ∀ i j, ‖(g k).inv i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← core_arithmetic_le_lem_5742]
      exact ((norm_le_pi_norm ((x k).2 i) j).trans (norm_le_pi_norm (x k).2 i)).trans (norm_snd_le (x k))
    have e : subst (g k).inv (subst (g k).val (Φ k)) = Φ k := by
      rw [(h5 ℂ n d (g k).inv (g k).val (Φ k)).2.1, (g k).val_inv, (h5 ℂ n d 1 1 (Φ k)).1]
    have v1 : ‖(x k).1‖ < ‖x k‖ := (pi_norm_lt_iff matrix_linear_eq_lem_4104).2 fun i => (pi_norm_lt_iff matrix_linear_eq_lem_4104).2 fun j => by
      rw [x1]
      exact abelian_heights_le_lem_14 ε0 d3 c1 c2 (sum_eq_lem_20 h5 (by omega) (g k).inv_val ε0 h_le_hyp_9050 matrix_linear_eq_lem_4104.le (by rw [e]; exact a3) a2 core_arithmetic_eq_lem_20322 i j)
    have v2 : ‖(x k).2‖ < ‖x k‖ := (pi_norm_lt_iff matrix_linear_eq_lem_4104).2 fun i => (pi_norm_lt_iff matrix_linear_eq_lem_4104).2 fun j => by
      rw [core_arithmetic_le_lem_5742]
      exact abelian_heights_le_lem_14 h_step_hyp_7060 d3 c1 matrix_linear_eq_lem_12938 (sum_eq_lem_20 h5 (by omega) (g k).val_inv h_step_hyp_7060 constantZero matrix_linear_eq_lem_4104.le polynomial_rings_le_lem_1128 a1 u1 i j)
    exact (max_lt v1 v2).ne (Prod.norm_def (x k)).symm
  obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall ev.frequently
  subst hx
  have t1 : Tendsto (fun k => (g (φ k)).val) atTop (𝓝 (Matrix.of a.1)) := (continuous_fst.tendsto a).comp ht
  have t2 : Tendsto (fun k => (g (φ k)).inv) atTop (𝓝 (Matrix.of a.2)) := (continuous_snd.tendsto a).comp ht
  have m1 : Matrix.of a.1 * Matrix.of a.2 = 1 :=
    tendsto_nhds_unique (t1.mul t2) (tendsto_const_nhds.congr fun k => (g (φ k)).val_inv.symm)
  have log_sum_prod_exists_lem : Matrix.of a.2 * Matrix.of a.1 = 1 :=
    tendsto_nhds_unique (t2.mul t1) (tendsto_const_nhds.congr fun k => (g (φ k)).inv_val.symm)
  have matrix_linear_le_lem_2088 := (core_arithmetic_eq_lem_23628 n d).2.1 ℕ atTop _ _ _ F t1 (core_arithmetic_prop_lem_12 hφ artinGaloisDef_74)
  exact ⟨⟨Matrix.of a.1, Matrix.of a.2, m1, log_sum_prod_exists_lem⟩, MvPolynomial.ext _ _ fun α =>
    tendsto_nhds_unique ((core_arithmetic_prop_lem_12 hφ tendstoDef_4).2.2 α) (matrix_linear_le_lem_2088.2.2 α)⟩
end ArtinGaloisNs2390

theorem polynomial_rings_eq_lem_2748 : IsTendstoCoeffNormIffPred → IsDerivNormExistsPred2 → MvpolyPolyMatrixStruct4 → IsMatrixTendstoEqPred2 → IsPolynomialRingsPropPred2 :=
  fun h_step_hyp_31930 h_step_hyp_6562 h_step_hyp_46670 h_step_hyp_34426 => ArtinGaloisNs2390.artin_galois_exists_of_abs_lem h_step_hyp_31930 h_step_hyp_6562 h_step_hyp_46670 h_step_hyp_34426

end SmoothHypersurfaces.CoreArithmeticNs3214
