import Proofs.Matrix.MatrixDetLinearMapLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Complex Filter Topology Metric aux_sym_6671.H aux_sym_6671.Z
open aux_sym_6671.Z.aux_sym_9554 (row det_complex_lem_6 aux_lem_30049 aux_mem_lem_2212 aux_sym_877 aux_sym_3926 aux_sym_5950)
open aux_sym_6671.aux_sym_10665 (auxDef_10560 aux_decl_156 aux_sym_4497)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_9078.F (aux_sym_138)
variable {κ : Type} [Fintype κ] {D : AuxStruct54} {c : AuxStruct68 D} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem aux_sym_216 (lo : Z.auxDef_9967) (hr : detComplexAnalyticDef_4) (wr : aux_sym_298.complexDef_385) (cn : auxDef_10560) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (aux_sym_4243 : ∀ i, D.AuxStruct153 3 k fun y => θ y i) {v₁ : aux_sym_8737 c.N} (h₁ : v₁ ∈ c.Ω) (a : D.AuxNs3719) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → aux_sym_8737 c.N → κ → ℂ), aux_sym_4497 D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = aux_sym_138 θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos aux_sym_4243 fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => aux_sym_4243 _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := aux_sym_298.aux_sym_7565 b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (det_complex_lem_6 hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, aux_sym_10729, hB⟩ := aux_lem_30049 b.aux_sym_5811
  obtain ⟨δ, δ0, s, K, -, aux_sym_1123, aux_sym_9204⟩ := aux_sym_10665.P.aux_sym_3679 c h₁
  obtain ⟨R, hR⟩ := aux_sym_1123.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := aux_sym_10665.P.aux_decl_373 (D := aux_sym_10665.P.aux_sym_8370 x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, aux_sym_4746, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, aux_sym_4497 D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t aux_sym_5026 v aux_sym_6589 => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (aux_sym_5026.2 _ (c.bij.1 v (s aux_sym_6589)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (aux_sym_10665.P.aux_sym_95 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (aux_sym_4567.aux_le_lem_10202
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t aux_sym_5026.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (aux_sym_9204 aux_sym_6589)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ aux_sym_5026 m le hρ => ?_⟩
  have aux_sym_5420 : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v aux_sym_6589 =>
    ((hA i _ (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v aux_sym_6589).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t aux_sym_5026 v aux_sym_6589).1).congr
      ((c.op.1.eventually_mem aux_sym_6589).mono fun v aux_sym_6589 => congrArg (θ · i) (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v aux_sym_6589).1)).2.1)
  have x := aux_mem_lem_2212 m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, aux_sym_4537⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_step_22784 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => aux_sym_4537 i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_step_22784)
  obtain ⟨I, hI⟩ := aux_sym_877 (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => aux_sym_4537 i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (aux_sym_3926 ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have aux_sym_5336 := fun v (aux_sym_6589 : v ∈ ball v₁ r) => aux_sym_5950 (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v aux_sym_6589 =>
    (aux_sym_5420 i v (s aux_sym_6589)).differentiableAt.differentiableWithinAt) (hG t aux_sym_5026) δ0 h_step_22784 ne ((mem_ball.1 aux_sym_6589).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v aux_sym_6589 => ?_, fun v aux_sym_6589 => ⟨(aux_sym_5336 v aux_sym_6589).2.1, (congrArg norm (hρ _ v (s (aux_sym_5336 v aux_sym_6589).1))).trans_le (aux_sym_5336 v aux_sym_6589).2.2⟩,
    mono le (le_max_right _ _) (aux_sym_3926 ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (aux_sym_4537 i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (aux_sym_5336 v aux_sym_6589).1
    exact (analyticAt_pi_iff.2 fun p => (aux_sym_5420 (I p) v w).fun_div (aux_sym_5420 i₀ v w) (aux_sym_5336 v aux_sym_6589).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := det_complex_lem_6 hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.aux_sym_9256 (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => aux_sym_138 θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t aux_sym_5026 v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (aux_sym_5026.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t aux_sym_5026 v₁ h₁).2).trans (mul_one _)))
  have aux_sym_7858 := ((cn D).1 _ (aux_sym_4567.aux_lem_24750 aux_sym_5026.1) _ x₁ _ (aux_sym_4567.aux_lem_4067 aux_sym_5026 x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (aux_sym_4567.aux_lem_24750 aux_sym_5026.1).1] at aux_sym_7858
  replace aux_sym_7858 := aux_sym_7858.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have aux_sym_3336 := norm_nonneg (D.aux_sym_9256 (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have aux_sym_3055 := aux_sym_10665.P.aux_sym_95 (t *ᵥ c.pt v₁)
  generalize ‖D.aux_sym_9256 (t.map ofReal) (c.pt v₁)‖ = j at aux_sym_7858 aux_sym_3336 ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 aux_sym_3055 ⊢
  have aux_sym_7167 : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left aux_sym_7858 (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) aux_sym_3055
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left aux_sym_7167
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end aux_sym_6671.aux_sym_2639.aux_sym_4937
