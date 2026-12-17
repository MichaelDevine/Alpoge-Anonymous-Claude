import Proofs.Polynomial.PolyMatrixDet103
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5415
open aux_sym_6671 aux_sym_6671.L Matrix Complex Metric
open aux_sym_2639.aux_sym_4937 (aux_sym_262 norm_card_le_of_matrix_lem_2)
variable {D : AuxStruct54} {b : ℕ}

theorem aux_sym_3923 (aux_sym_8675 : 4 ≤ b) (l : D.n ≤ b) (h : ∀ y ∈ D.X, let T := b * (1 + ‖y‖) ^ 2
    (∀ x, ‖x‖ ^ 2 ≤ T * (x ⬝ᵥ D.aux_sym_6532 y *ᵥ x)) ∧ ∀ i j, |D.aux_sym_6532 y i j| ≤ T) (U y N v) (o : D.aux_sym_5787 U y) (p : D.AuxNs244 U N v) (i j) :
    |(v i j : ℝ)| ≤ N * (b * (1 + ‖y‖)) ^ b := by
  obtain ⟨h1, h2⟩ := h y o.1
  obtain ⟨m, z⟩ := p.2 (Pi.single j 1)
  have k := aux_sym_122.aux_lem_7492 (toLinearMap₂' ℝ (aux_sym_9261 D.L ℝ) (aux_sym_8218 ((N : ℚ) • aux_sym_7755 (Pi.single j 1) - aux_sym_7755 (v *ᵥ Pi.single j 1)))) ⊥ (fun a ha => by
    rw [toLinearMap₂'_apply', aux_sym_122.aux_eq_lem_5730, z a ha]; simp) (aux_sym_122.aux_mem_lem_1262 o (aux_sym_122.aux_lem_33201 m))
  have e : |(v i j : ℝ)| ≤ ‖aux_sym_8218 (aux_sym_7755 (v *ᵥ Pi.single j 1))‖ := le_of_eq_of_le (by simp [aux_sym_8218, aux_sym_7755]) (norm_le_pi_norm _ i)
  rw [toLinearMap₂'_apply', Submodule.mem_bot, ← neg_eq_zero, ← aux_sym_122.aux_lem_31129, show aux_sym_8218 ((N : ℚ) • aux_sym_7755 (Pi.single j 1) -
    aux_sym_7755 (v *ᵥ Pi.single j 1)) = Pi.single j (N : ℝ) - aux_sym_8218 (aux_sym_7755 (v *ᵥ Pi.single j 1)) from funext fun a => by
      by_cases c : a = j <;> simp [aux_sym_8218, aux_sym_7755, c], sub_dotProduct, single_dotProduct, sub_eq_zero] at k
  generalize aux_sym_8218 (aux_sym_7755 (v *ᵥ Pi.single j 1)) = w at k e
  have aux_sym_8407 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (le_trans (by decide) aux_sym_8675)
  have n : (D.n : ℝ) ≤ b ^ 2 := (Nat.cast_le.2 l).trans (le_self_pow₀ aux_sym_8407 two_ne_zero)
  have q : D.n * (b * (1 + ‖y‖) ^ 2) ^ 2 ≤ (b * (1 + ‖y‖)) ^ b := ((mul_le_mul_of_nonneg_right n (by positivity)).trans_eq (by ring)).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le aux_sym_8407 (le_add_of_nonneg_right (norm_nonneg y))) aux_sym_8675)
  have aux_sym_8380 : 0 ≤ b * (1 + ‖y‖) ^ 2 := by positivity
  replace h1 := h1 w
  generalize b * (1 + ‖y‖) ^ 2 = T at h1 h2 q aux_sym_8380
  have s : (D.aux_sym_6532 y *ᵥ w) j ≤ D.n * (T * ‖w‖) := (Finset.sum_le_card_nsmul Finset.univ (fun a => D.aux_sym_6532 y j a * w a) _ fun a _ =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (h2 j a) (norm_le_pi_norm w a) (abs_nonneg _) aux_sym_8380))).trans_eq (by simp)
  have t := h1.trans (mul_le_mul_of_nonneg_left (k.symm.trans_le (mul_le_mul_of_nonneg_left s N.cast_nonneg)) aux_sym_8380)
  refine e.trans (le_trans (le_of_not_gt fun c => ?_) (mul_le_mul_of_nonneg_left q N.cast_nonneg))
  linarith [mul_pos (lt_of_le_of_lt (by positivity) c) (sub_pos.2 c)]

theorem aux_sym_1303 {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (a : E →L[ℂ] V →L[ℂ] V) (F : V →L[ℂ] W) {e : E} {y : V} {x b : ℝ} (x1 : 1 ≤ x)
    (ha : ‖a‖ ≤ x) (he : ‖e‖ ≤ 1) (hF : ‖F‖ ≤ x) (hy : ‖y‖ ≤ x) (hb : 200 * x ^ 4 ≤ b) (z : a e y = 0) {q M : E → V →L[ℂ] V}
    (hq : ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g)) (hM : ∀ g, M g = q g * a g * (q e * a e) + (1 - q g * a g) * (1 - q e * a e))
    (m1 : M e = 1) {Φ : E → W} (hΦ : ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g y)))) : DifferentiableOn ℂ Φ (ball e b⁻¹) ∧
      (∀ g ∈ ball e b⁻¹, IsUnit (M g) ∧ ‖Φ g‖ ≤ b * ‖g - e‖) ∧ ∀ d, fderiv ℂ Φ e d = F (I • q e (a d y)) := by
  have aux_sym_647 : 1 ≤ x ^ 4 := one_le_pow₀ x1
  have aux_sym_9368 : 1 ≤ x ^ 2 := one_le_pow₀ x1
  have aux_sym_3389 : 0 < b := by linarith
  have n1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have aux_sym_572 := a.differentiable
  have dq : Differentiable ℂ q := by rw [funext hq]; fun_prop
  have aux_sym_1133 : Differentiable ℂ M := by rw [funext hM]; fun_prop
  have aux_sym_8407 : ∀ g ∈ ball e 1, ‖q g‖ ≤ 2 * x ∧ ‖q g * a g‖ ≤ 4 * x ^ 2 ∧ ‖1 - q g * a g‖ ≤ 5 * x ^ 2 := fun g m => by
    have u : ‖a g‖ ≤ x * 2 := a.le_of_opNorm_le_of_le ha (by linarith [norm_sub_norm_le g e, mem_ball_iff_norm.1 m])
    have v : ‖q g‖ ≤ 2 * x := by
      have := norm_sub_le (I • (1 : V →L[ℂ] V)) (a g)
      rw [norm_smul, norm_I] at this
      rw [hq, norm_smul, norm_inv, Complex.norm_two]
      linarith
    have w : ‖q g * a g‖ ≤ 4 * x ^ 2 := (norm_mul_le_of_le v u).trans_eq (by ring)
    exact ⟨v, w, (norm_sub_le _ _).trans (by linarith)⟩
  have aux_sym_6691 : ∀ g ∈ ball e b⁻¹, g ∈ ball e 1 ∧ ‖1 - M g‖ ≤ 2⁻¹ := fun g m => by
    have u := ball_subset_ball (inv_le_one_of_one_le₀ (by linarith)) m
    have o := aux_sym_8407 e (mem_ball_self one_pos)
    have v := aux_sym_2639.aux_sym_4937.aux_lem_16783 (B := 41 * x ^ 4) one_pos aux_sym_1133.differentiableOn (fun g m => (congrArg _ (hM g)).trans_le ((norm_add_le_of_le
      (norm_mul_le_of_le (aux_sym_8407 g m).2.1 o.2.1) (norm_mul_le_of_le (aux_sym_8407 g m).2.2 o.2.2)).trans_eq (by ring))) u
    have w := mem_ball_iff_norm.1 m
    rw [← mul_one b⁻¹, lt_inv_mul_iff₀ aux_sym_3389] at w
    rw [m1, norm_sub_rev (M g)] at v
    exact ⟨u, by linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e))]⟩
  have aux_sym_5404 : ∀ g ∈ ball e b⁻¹, IsUnit (M g) := fun g m =>
    sub_sub_cancel 1 (M g) ▸ isUnit_one_sub_of_norm_lt_one ((aux_sym_6691 g m).2.trans_lt (by norm_num))
  have aux_sym_9486 : ∀ g ∈ ball e b⁻¹, DifferentiableAt ℂ (fun g => F ∘L (I • (Ring.inverse (M g) * q g))) g := fun g m =>
    (differentiableAt_const F).clm_comp ((((aux_sym_1133 g).inverse (aux_sym_5404 g m)).mul (dq g)).const_smul I)
  have aux_sym_3847 : Φ = fun g => (F ∘L (I • (Ring.inverse (M g) * q g))) (a.flip y g) := funext hΦ
  refine ⟨fun g m => aux_sym_3847 ▸ ((aux_sym_9486 g m).clm_apply (a.flip y).differentiableAt).differentiableWithinAt, fun g m => ⟨aux_sym_5404 g m, ?_⟩, fun d => ?_⟩
  · have u : ‖Ring.inverse (M g)‖ ≤ 2 := by
      have := norm_add_le_of_le n1 (norm_mul_le_of_le (aux_sym_6691 g m).2 (le_refl ‖Ring.inverse (M g)‖))
      rw [sub_mul, one_mul, Ring.mul_inverse_cancel _ (aux_sym_5404 g m), add_sub_cancel] at this
      linarith
    have v := (a (g - e)).le_of_opNorm_le_of_le (a.le_of_opNorm_le ha (g - e)) hy
    rw [map_sub, _root_.sub_apply, z, sub_zero] at v
    have w := ContinuousLinearMap.le_of_opNorm_le_of_le _ u ((q g).le_of_opNorm_le_of_le (aux_sym_8407 g (aux_sym_6691 g m).1).1 v)
    rw [hΦ]
    refine (F.le_of_opNorm_le_of_le hF (le_of_eq_of_le (by rw [norm_smul, norm_I, one_mul]) w)).trans ?_
    linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (g - e)), mul_nonneg (zero_le_one.trans aux_sym_647) (norm_nonneg (g - e))]
  · rw [aux_sym_3847, ((aux_sym_9486 e (mem_ball_self (inv_pos.2 aux_sym_3389))).hasFDerivAt.clm_apply (a.flip y).hasFDerivAt).fderiv]
    simp [z, m1]

theorem linear_map_complex_le_of_matrix_lem (c : aux_sym_298.AuxStruct68 D) {G : Matrix (Fin c.N) (Fin D.n) ℂ} {R R' X b : ℝ} (aux_sym_9222 : 0 ≤ R) (aux_sym_8421 : 0 ≤ R') (s : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R)
    (aux_sym_2778 : ‖aux_sym_135 D.y₀‖ ≤ R + 1) (aux_sym_10825 : G * c.B = 1) (G2 : ∀ i j, ‖G i j‖ ≤ R') (hX : X = D.n * (D.n * R * (D.n * (R + 1))) + D.n * R' + (R + 1))
    (hb : 200 * X ^ 4 ≤ b) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : aux_sym_3583 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ), 0 < b⁻¹ ∧ 0 < b ∧
    DifferentiableOn ℂ Φ (ball (aux_sym_262 1) b⁻¹) ∧ (∀ h ∈ ball (aux_sym_262 1) b⁻¹, ‖Φ h - c.cd D.y₀‖ ≤ b * ‖h - aux_sym_262 1‖) ∧
    (∀ Z, fderiv ℂ Φ (aux_sym_262 1) (aux_sym_262 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, aux_sym_10665.aux_sym_4497 D h → aux_sym_262 (h.map ofReal) ∈ ball (aux_sym_262 1) b⁻¹ → c.pt (Φ (aux_sym_262 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := aux_sym_10665.P.aux_sym_4150 (D := D)
  have t1 : (0 : ℝ) ≤ D.n * (D.n * R * (D.n * (R + 1))) := by positivity
  have t2 : (0 : ℝ) ≤ D.n * R' := by positivity
  have aux_sym_2679 : 0 < X := by linarith
  have aux_sym_3389 : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨f, hf⟩ : ∃ f : (Fin D.n → Fin D.n → ℂ) →ₗ[ℂ] aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_3583 D.n ℂ, ∀ g v, f g v = ad D.L ℂ (of g *ᵥ aux_sym_135 D.y₀) *ᵥ v :=
    ⟨toLin'.toLinearMap ∘ₗ aux_sym_5248 D.L ℂ ∘ₗ LinearMap.applyₗ (aux_sym_135 D.y₀) ∘ₗ toLin'.toLinearMap ∘ₗ (ofLinearEquiv ℂ).toLinearMap, fun _ _ => rfl⟩
  have fb : ∀ g v, ‖f g v‖ ≤ X * ‖g‖ * ‖v‖ := fun g v => by
    have u := (norm_card_le_of_matrix_lem_2 (M := of g) (norm_nonneg g) (fun i j => (norm_le_pi_norm (g i) j).trans (norm_le_pi_norm g i)) _).trans
      (mul_le_mul_of_nonneg_left aux_sym_2778 (by positivity))
    rw [hf]
    generalize of g *ᵥ aux_sym_135 D.y₀ = w at u
    have := norm_card_le_of_matrix_lem_2 (M := ad D.L ℂ w) (by positivity) (fun i j => le_of_eq_of_le (by
      simp [ad, Matrix.sum_apply, mulVec, dotProduct, mul_comm]) ((norm_le_pi_norm _ ()).trans ((norm_card_le_of_matrix_lem_2 (M := of fun _ k =>
        (D.L.c k i j : ℂ)) aux_sym_9222 (fun _ k => (norm_intCast _).trans_le (s k i j)) w).trans
          (mul_le_mul_of_nonneg_left u (by positivity))))) v
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (show
      D.n * (D.n * R * (D.n * (R + 1))) ≤ (X : ℝ) by linarith) (norm_nonneg g))) (norm_nonneg v))
  obtain ⟨a, a1, a2⟩ : ∃ a : (Fin D.n → Fin D.n → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ →L[ℂ] aux_sym_3583 D.n ℂ, ‖a‖ ≤ X ∧ ∀ g v,
      a (aux_sym_262 g) v = ad D.L ℂ (g *ᵥ aux_sym_135 D.y₀) *ᵥ v := ⟨f.mkContinuous₂ X fb, f.mkContinuous₂_norm_le aux_sym_2679.le fb, fun g => hf _⟩
  obtain ⟨F, f1, f2⟩ : ∃ F : aux_sym_3583 D.n ℂ →L[ℂ] Fin c.N → ℂ, ‖F‖ ≤ X ∧ ∀ v, F v = G *ᵥ v := ⟨_, G.mulVecLin.mkContinuous_norm_le aux_sym_2679.le
    fun v => (norm_card_le_of_matrix_lem_2 aux_sym_8421 G2 v).trans (mul_le_mul_of_nonneg_right (by rw [Fintype.card_fin]; linarith) (norm_nonneg v)), fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : _ → aux_sym_3583 D.n ℂ →L[ℂ] aux_sym_3583 D.n ℂ, ∀ g, q g = (2 : ℂ)⁻¹ • (I • 1 - a g) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : _ → aux_sym_3583 D.n ℂ →L[ℂ] aux_sym_3583 D.n ℂ, ∀ g, M g = q g * a g * (q (aux_sym_262 1) * a (aux_sym_262 1)) +
    (1 - q g * a g) * (1 - q (aux_sym_262 1) * a (aux_sym_262 1)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → Fin c.N → ℂ, ∀ g, Φ g = F (I • Ring.inverse (M g) (q g (a g (aux_sym_135 D.y₀)))) := ⟨_, fun _ => rfl⟩
  have aux_sym_1323 : ∀ g v, q g v = (2 : ℂ)⁻¹ • (I • v - a g v) := fun g v => by rw [hq]; rfl
  have e1 : (1 : aux_sym_5046 D.n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have p1 : ∀ (g : aux_sym_5046 D.n ℝ) v, q (aux_sym_262 (g.map ofReal)) (a (aux_sym_262 (g.map ofReal)) v) = D.pm (g *ᵥ D.y₀) *ᵥ v := fun g v => by
    rw [aux_sym_1323, a2, a2, ← eq_of_matrix_lem_759, AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  have p0 := p1 1
  rw [e1, one_mulVec] at p0
  have p2 : ∀ (g : aux_sym_5046 D.n ℝ) v, M (aux_sym_262 (g.map ofReal)) v = (D.pm (g *ᵥ D.y₀) * D.pm D.y₀ + (1 - D.pm (g *ᵥ D.y₀)) * (1 - D.pm D.y₀)) *ᵥ v :=
    fun g v => by
      simp only [hM, _root_.add_apply, ContinuousLinearMap.mul_apply, _root_.sub_apply,
        ContinuousLinearMap.one_apply, p0, p1, add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨d1, d2, d3⟩ := aux_sym_1303 a F (e := aux_sym_262 1) (show (1 : ℝ) ≤ X by linarith) a1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by rw [aux_sym_262, one_apply]; split_ifs <;> simp) f1 (by linarith) hb
    (by rw [a2, one_mulVec, aux_sym_6513]) hq hM (ContinuousLinearMap.ext fun v => by
      rw [← e1, p2]
      simp only [add_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub, aux_sym_2902.Ab.aux_eq_lem_4174 m0, ContinuousLinearMap.one_apply]
      abel) hΦ
  have aux_sym_838 : ∀ g : aux_sym_5046 D.n ℝ, g *ᵥ D.y₀ ∈ D.X → aux_sym_262 (g.map ofReal) ∈ ball (aux_sym_262 1) (b : ℝ)⁻¹ → Φ (aux_sym_262 (g.map ofReal)) = c.cd (g *ᵥ D.y₀) :=
    fun g u m => by
      have k := fun w => (p2 g _).symm.trans (ContinuousLinearMap.ext_iff.1 (Ring.mul_inverse_cancel _ (d2 _ m).1) w)
      have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ⟨_, k w⟩))
      rw [hΦ, p1, f2, ← one_mulVec (c.cd _), ← aux_sym_10825, ← mulVec_mulVec, (c.bij.2 _ u).2.2]
      exact congrArg (fun w => G *ᵥ I • w) ((one_mulVec _).symm.trans ((congrArg (· *ᵥ _) i.symm).trans ((mulVec_mulVec _ _ _).symm.trans
        (congrArg _ (k _)))))
  have aux_sym_2364 := aux_sym_838 1 (by rwa [one_mulVec]) (e1.symm ▸ mem_ball_self (inv_pos.2 aux_sym_3389))
  have aux_sym_7726 := (d2 _ (mem_ball_self (inv_pos.2 aux_sym_3389))).2
  rw [e1, one_mulVec] at aux_sym_2364
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, aux_sym_2364] at aux_sym_7726
  refine ⟨Φ, G.mulVecLin ∘ₗ (D.pm D.y₀).mulVecLin, inv_pos.2 aux_sym_3389, aux_sym_3389, d1, fun g m => by rw [aux_sym_7726, sub_zero]; exact (d2 g m).2,
    fun Z => ⟨?_, ?_⟩, fun g r m => (congrArg c.pt (aux_sym_838 g (r.2 _ m0) m)).trans (c.bij.2 _ (r.2 _ m0)).2.1⟩
  · have j := congrArg (· *ᵥ Z) (complex_eq_lem_155 D.mem)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec] at j
    rw [d3, f2, aux_sym_1323, a2, a2, one_mulVec, aux_eq_lem_10312 _ (aux_sym_135 D.y₀), aux_eq_lem_10312 Z, mulVec_neg, neg_neg, j, sub_neg_eq_add, smul_comm, smul_add, smul_smul,
      I_mul_I, neg_one_smul, neg_add_eq_sub]
    refine congrArg (G *ᵥ ·) ?_
    rw [mulVecLin_apply, AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
  · obtain ⟨w, hw⟩ := aux_sym_298.MatrixDetNs28.aux_decl_369 c aux_lem_25823 aux_lem_31058 Z
    show c.B *ᵥ G *ᵥ D.pm D.y₀ *ᵥ Z = _
    rw [← hw, mulVec_mulVec w G, aux_sym_10825, one_mulVec]

end aux_sym_4729.AuxNs5415
