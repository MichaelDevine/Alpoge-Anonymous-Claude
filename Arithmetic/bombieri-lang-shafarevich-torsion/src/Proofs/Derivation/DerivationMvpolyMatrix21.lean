import Proofs.MvPolynomial.MvpolyMatrixDet55

set_option autoImplicit false
noncomputable section

open MvPolynomial Filter Topology Matrix

namespace aux_sym_4033.aux_sym_8701
namespace aux_sym_8303
variable {n d : ℕ} {Φ : ℕ → aux_sym_7951 n} {F : aux_sym_7951 n}

theorem aux_sym_378 (h0 : aux_decl_493) (h : eventuallyDef_16 d atTop Φ F) (ℓ : aux_sym_7951 n →ₗ[ℂ] ℂ) :
    Tendsto (fun k => ℓ (Φ k)) atTop (𝓝 (ℓ F)) := by
  obtain ⟨s, -, hs⟩ := (h0 n d).2.1
  have e : ∀ P : aux_sym_7951 n, P.IsHomogeneous d → ∑ α ∈ s, P.coeff α * ℓ (monomial α 1) = ℓ P := fun P hP => by
    rw [congrArg ℓ (hs P hP).1]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [← e F h.1]
  exact (tendsto_finsetSum s fun α _ => (h.2.2 α).mul_const _).congr' (h.2.1.mono fun k hk => e _ hk)

theorem aux_sym_4440 (h0 : aux_decl_493) (h : eventuallyDef_16 d atTop Φ F) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ k in atTop, ∀ i j, ‖eval (Pi.single j 1 : Fin n → ℂ) (pderiv i (Φ k))‖ ≤ B := by
  have t : Tendsto (fun k (q : Fin n × Fin n) => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) atTop
      (𝓝 fun q => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 F)) :=
    tendsto_pi_nhds.2 fun q => aux_sym_378 h0 h
      ((aeval (Pi.single q.2 1 : Fin n → ℂ) : aux_sym_7951 n →ₐ[ℂ] ℂ).toLinearMap ∘ₗ (pderiv q.1 : Derivation ℂ (aux_sym_7951 n) (aux_sym_7951 n)).toLinearMap)
  exact ⟨_, (norm_nonneg _).trans (lt_add_one _).le, (t.norm.eventually (eventually_le_nhds (lt_add_one _))).mono
    fun k hk i j => (norm_le_pi_norm
      (fun q : Fin n × Fin n => eval (Pi.single q.2 1 : Fin n → ℂ) (pderiv q.1 (Φ k))) (i, j)).trans hk⟩

theorem low (h0 : aux_decl_493) (h3 : mvpolyComplexNormDef_4) (d1 : 1 ≤ d) (hF : mvpolyDef_82 F) (h : eventuallyDef_16 d atTop Φ F) :
    ∃ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ x : Fin n → ℂ,
      ε * ‖x‖ ^ (d - 1) * ‖x‖ ≤ ‖fun i => eval x (pderiv i (Φ k))‖ * ‖x‖ := by
  obtain ⟨δ, δ0, ε, ε0, hh⟩ := h3 n d F d1 ⟨h.1, hF⟩
  refine ⟨ε, ε0, ?_⟩
  filter_upwards [h.2.1, (((h0 n d).2.2.1 ℕ atTop Φ F h.1 h.2.1).1 h).eventually (eventually_lt_nhds δ0)] with k h1 h2
  have h4 := (hh (Φ k - F) (h1.sub h.1) h2).2
  rwa [add_sub_cancel] at h4

theorem aux_sym_110 (h5 : mvpolyMatrixRingHomDef_2) (d2 : 2 ≤ d) {g h : Matrix (Fin n) (Fin n) ℂ} (hg : h * g = 1) {Q : aux_sym_7951 n} {ε B b : ℝ}
    (ε0 : 0 < ε) (aux_sym_9577 : 0 ≤ B) (aux_sym_3389 : 0 ≤ b)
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
      exact mul_le_mul (up m j) (hb m l) (norm_nonneg _) aux_sym_9577
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have h2 : ‖g i j‖ ≤ ‖y‖ := by
    rw [← e]
    exact norm_le_pi_norm y i
  have h3 : ε * ‖y‖ ^ (d - 1) ≤ n * B * b := by
    by_cases aux_sym_3129 : ‖y‖ = 0
    · rw [aux_sym_3129, zero_pow (by omega), mul_zero]
      exact p0
    · exact (le_of_mul_le_mul_right (lo y) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm aux_sym_3129))).trans h1
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) ε0.le).trans h3

theorem aux_sym_373 {ε C b z : ℝ} (ε0 : 0 < ε) (d3 : 3 ≤ d) (aux_sym_8407 : 1 < b) (hb : C / ε < b) (h : ε * z ^ (d - 1) ≤ C * b) : z < b := by
  by_contra hz
  have aux_sym_3389 : 0 < b := by linarith
  have h1 : b ^ 2 ≤ z ^ (d - 1) :=
    (pow_le_pow_right₀ aux_sym_8407.le (by omega)).trans (pow_le_pow_left₀ aux_sym_3389.le (not_lt.1 hz) _)
  rw [div_lt_iff₀ ε0] at hb
  have h2 := mul_le_mul_of_nonneg_left h1 ε0.le
  have h3 := mul_lt_mul_of_pos_right hb aux_sym_3389
  generalize z ^ (d - 1) = w at h h2
  linarith

theorem aux_sym_60 {φ : ℕ → ℕ} (hφ : StrictMono φ) (h : eventuallyDef_16 d atTop Φ F) : eventuallyDef_16 d atTop (fun k => Φ (φ k)) F :=
  ⟨h.1, hφ.tendsto_atTop.eventually h.2.1, fun α => (h.2.2 α).comp hφ.tendsto_atTop⟩

theorem aux_lem_241 (h0 : aux_decl_493) (h3 : mvpolyComplexNormDef_4) (h5 : mvpolyMatrixRingHomDef_2) (aux_sym_10106 : mvpolyMatrixComplexDef_51) : auxDef_210 := by
  intro n d Φ g F G d3 hF hG aux_sym_410 aux_sym_987
  obtain ⟨B, aux_sym_9577, aux_sym_6110⟩ := aux_sym_4440 h0 aux_sym_410
  obtain ⟨B', h_step_32313, bG⟩ := aux_sym_4440 h0 aux_sym_987
  obtain ⟨ε, ε0, lF⟩ := low h0 h3 (by omega) hF aux_sym_410
  obtain ⟨ε', h_step_6182, aux_sym_6553⟩ := low h0 h3 (by omega) hG aux_sym_987
  obtain ⟨x, hx⟩ : ∃ x : ℕ → (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ),
      x = fun k => (fun i j => (g k).val i j, fun i j => (g k).inv i j) := ⟨_, rfl⟩
  have ev : ∀ᶠ k in atTop, x k ∈ Metric.closedBall 0 (max 1 (max (n * B' / ε) (n * B / ε'))) := by
    filter_upwards [aux_sym_6110, bG, lF, aux_sym_6553] with k a1 a2 a3 aux_sym_6438
    rw [mem_closedBall_zero_iff]
    by_contra c
    obtain ⟨c1, c2⟩ := max_lt_iff.1 (not_le.1 c)
    obtain ⟨c2, aux_sym_10146⟩ := max_lt_iff.1 c2
    have aux_sym_3389 : 0 < ‖x k‖ := zero_lt_one.trans c1
    have x1 : ∀ i j, (x k).1 i j = (g k).val i j := fun i j => by rw [hx]
    have aux_sym_9368 : ∀ i j, (x k).2 i j = (g k).inv i j := fun i j => by rw [hx]
    have u1 : ∀ i j, ‖(g k).val i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← x1]
      exact ((norm_le_pi_norm ((x k).1 i) j).trans (norm_le_pi_norm (x k).1 i)).trans (norm_fst_le (x k))
    have aux_sym_8753 : ∀ i j, ‖(g k).inv i j‖ ≤ ‖x k‖ := fun i j => by
      rw [← aux_sym_9368]
      exact ((norm_le_pi_norm ((x k).2 i) j).trans (norm_le_pi_norm (x k).2 i)).trans (norm_snd_le (x k))
    have e : subst (g k).inv (subst (g k).val (Φ k)) = Φ k := by
      rw [(h5 ℂ n d (g k).inv (g k).val (Φ k)).2.1, (g k).val_inv, (h5 ℂ n d 1 1 (Φ k)).1]
    have v1 : ‖(x k).1‖ < ‖x k‖ := (pi_norm_lt_iff aux_sym_3389).2 fun i => (pi_norm_lt_iff aux_sym_3389).2 fun j => by
      rw [x1]
      exact aux_sym_373 ε0 d3 c1 c2 (aux_sym_110 h5 (by omega) (g k).inv_val ε0 h_step_32313 aux_sym_3389.le (by rw [e]; exact a3) a2 aux_sym_8753 i j)
    have v2 : ‖(x k).2‖ < ‖x k‖ := (pi_norm_lt_iff aux_sym_3389).2 fun i => (pi_norm_lt_iff aux_sym_3389).2 fun j => by
      rw [aux_sym_9368]
      exact aux_sym_373 h_step_6182 d3 c1 aux_sym_10146 (aux_sym_110 h5 (by omega) (g k).val_inv h_step_6182 aux_sym_9577 aux_sym_3389.le aux_sym_6438 a1 u1 i j)
    exact (max_lt v1 v2).ne (Prod.norm_def (x k)).symm
  obtain ⟨a, -, φ, hφ, ht⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall ev.frequently
  subst hx
  have t1 : Tendsto (fun k => (g (φ k)).val) atTop (𝓝 (Matrix.of a.1)) := (continuous_fst.tendsto a).comp ht
  have t2 : Tendsto (fun k => (g (φ k)).inv) atTop (𝓝 (Matrix.of a.2)) := (continuous_snd.tendsto a).comp ht
  have m1 : Matrix.of a.1 * Matrix.of a.2 = 1 :=
    tendsto_nhds_unique (t1.mul t2) (tendsto_const_nhds.congr fun k => (g (φ k)).val_inv.symm)
  have aux_sym_1112 : Matrix.of a.2 * Matrix.of a.1 = 1 :=
    tendsto_nhds_unique (t2.mul t1) (tendsto_const_nhds.congr fun k => (g (φ k)).inv_val.symm)
  have aux_sym_9222 := (aux_sym_10106 n d).2.1 ℕ atTop _ _ _ F t1 (aux_sym_60 hφ aux_sym_410)
  exact ⟨⟨Matrix.of a.1, Matrix.of a.2, m1, aux_sym_1112⟩, MvPolynomial.ext _ _ fun α =>
    tendsto_nhds_unique ((aux_sym_60 hφ aux_sym_987).2.2 α) (aux_sym_9222.2.2 α)⟩
end aux_sym_8303

theorem aux_lem_12415 : aux_decl_493 → mvpolyComplexNormDef_4 → mvpolyMatrixRingHomDef_2 → mvpolyMatrixComplexDef_51 → auxDef_210 :=
  fun h_step_28153 h_step_5726 h_step_41248 h_step_30346 => aux_sym_8303.aux_lem_241 h_step_28153 h_step_5726 h_step_41248 h_step_30346

end aux_sym_4033.aux_sym_8701
