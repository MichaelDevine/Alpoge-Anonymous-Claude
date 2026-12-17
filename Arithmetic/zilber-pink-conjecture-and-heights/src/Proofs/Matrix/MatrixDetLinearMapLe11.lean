import Proofs.Matrix.MatrixSubmoduleLinearMap96

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_8566
open Matrix aux_sym_6671.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : aux_sym_5046 n ℝ} {L : MatrixSumStruct n} {y b : aux_sym_3583 n ℝ}
theorem norm_le_lem_243 (A : aux_sym_5046 n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem norm_le_lem_224 (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, aux_sym_7579, hR⟩ := (aux_sym_1588 h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem aux_eq_lem_8963 (c : aux_sym_6941 Q T) (f : ℝ → ℝ) (y : aux_sym_3583 n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem aux_le_lem_8413 (c : aux_sym_6941 Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : aux_sym_3583 n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem norm_ne_zero_lem_4 (L : MatrixSumStruct n) (y : aux_sym_3583 n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (aux_decl_24 L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (aux_decl_24 L y e)).det := by unfold aux_decl_24; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [aux_decl_24, aux_eq_zero_lem_1359]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem norm_le_lem_287 (h : y ∈ aux_sym_8060 L) : ∃ C, 0 < C ∧ ∀ x ∈ aux_sym_94 L y, ‖x‖ ≤ C * -(y ⬝ᵥ aux_sym_9261 L ℝ *ᵥ x) := by
  obtain ⟨R, aux_sym_7579, hR⟩ := norm_le_lem_224 (aux_lem_13689 h)
  obtain ⟨ε, e0, he⟩ := norm_ne_zero_lem_4 L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(aux_lem_2630 h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := exp_eq_zero_lem_11 h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, aux_sym_1112⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.aux_eq_lem_14386 ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), aux_eq_zero_lem_1359, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.aux_sym_173 ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := aux_le_lem_8413 c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.aux_sym_7358 a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := aux_le_lem_8413 c (fun a _ => g2 a) y
  rw [← aux_eq_lem_8963] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le aux_sym_1112 2).trans (hR _)
  have : -(y ⬝ᵥ aux_sym_9261 L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ aux_sym_9137 L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [aux_sym_9137, ← aux_eq_lem_3989 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, aux_eq_lem_13542]
  rw [e, (aux_eq_lem_10596 c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ aux_sym_9137 L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 aux_sym_7579.le]
  have aux_sym_10106 : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 aux_sym_7579.le]
  refine (sq_le_sq₀ (by positivity) aux_sym_10106).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 aux_sym_10106, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem aux_sym_4985 : normDef_19 := fun D => by
  obtain ⟨C, C0, h⟩ := norm_le_lem_287 D.mem
  obtain ⟨K, K0, k⟩ := norm_le_lem_243 (aux_sym_9261 D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (aux_sym_9261 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (aux_sym_9261 D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [aux_decl_12, dotProduct, aux_sym_8218, aux_sym_7755, Rat.cast_intCast] at h' ⊢
  linarith
theorem aux_lem_27734 (h : y ∈ aux_sym_8060 L) (p : aux_sym_8204 L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := norm_le_lem_243 (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [aux_sym_8511, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.aux_sym_387 (c.aux_eq_lem_5794 a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem aux_decl_162 : AuxNs475 := by
  intro D t U y N v ht h pj
  have aux_sym_9551 := aux_eq_zero_lem_1400 (pj.2 t).2
  rw [show aux_sym_8218 ((N : ℚ) • aux_sym_7755 t - aux_sym_7755 (v *ᵥ t)) = (N : ℝ) • aux_sym_8218 (aux_sym_7755 t) - aux_sym_8218 (aux_sym_7755 (v *ᵥ t)) from funext fun i => by simp [aux_sym_8218]] at aux_sym_9551
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at aux_sym_9551
  generalize aux_sym_8218 (aux_sym_7755 t) = T at ht aux_sym_9551
  obtain ⟨f, hf⟩ : ∃ f : aux_sym_3583 D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (aux_sym_9261 D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [aux_decl_12, hf] at ht aux_sym_9551
  have cl : IsClosed (D.aux_sym_179 U y) := (aux_lem_2630 D.mem).2.inter
    ((aux_sym_4713 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have aux_sym_6666 : y ∈ Metric.closedBall 0 (-f y) ∩ D.aux_sym_179 U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, aux_sym_6281⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, aux_sym_6666⟩ f.continuous.continuousOn
  have nz := aux_lem_1286 h hz
  replace aux_sym_6281 : ∀ x ∈ D.aux_sym_179 U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact aux_sym_6281 ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (aux_sym_6281 aux_sym_6666)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := aux_sym_7515 (pj.2 t).1
  replace e := (aux_eq_lem_7051 (L := D.L) _ _).trans ((congrArg aux_sym_8218 e).trans (funext fun _ => Rat.cast_zero : aux_sym_8218 0 = 0))
  generalize aux_sym_8218 (aux_sym_7755 (v *ᵥ t)) = s at aux_sym_9551 sU e
  have aux_sym_9445 : ad D.L ℝ z *ᵥ s = 0 := aux_eq_zero_lem_1310 nz _ (aux_sym_10238 nz.2.2 s sU) fun Y m => by
    obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ aux_sym_4354.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← aux_eq_lem_15803, zero_smul, aux_eq_zero_lem_1359, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        aux_sym_6281 _ (exp_mem_lem_5 nz ((aux_sym_4713 U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, aux_sym_5369, zero_mulVec, zero_add, ← aux_eq_lem_15803] at this
    rw [aux_eq_lem_8861, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, neg_neg, ← aux_sym_9551 _ (aux_mem_lem_300 nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ aux_sym_8218 a) *ᵥ s = 0 := by
    rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, aux_sym_9445, mulVec_zero, mulVec_zero, sub_zero]
  refine aux_lem_27734 (aux_sym_10142 hz.1) (aux_lem_13238 (aux_sym_10142 hz.1) _) (B := -f z) fun r => ?_
  have m := exp_mem_lem_5 nz ((aux_sym_4713 U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ aux_sym_8218 a) *ᵥ w ∈ LinearMap.ker (toBilin' (aux_sym_9261 D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← aux_eq_lem_8861, aux_sym_8511, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (aux_sym_9551 _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (aux_lem_6415 (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end aux_sym_6671.aux_sym_2902.aux_sym_8566
