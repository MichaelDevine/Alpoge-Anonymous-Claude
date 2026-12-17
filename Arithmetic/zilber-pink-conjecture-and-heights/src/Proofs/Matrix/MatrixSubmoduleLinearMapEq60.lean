import Proofs.Matrix.MatrixSubmoduleLinearMapLe12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.MatrixSubmoduleNs8
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_298.aux_sym_9507 aux_sym_6671.aux_sym_298.AuxNs5091 aux_sym_6671.aux_sym_298.MvpolyMatrixNs34 aux_sym_6671.aux_sym_298.aux_sym_3719 aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

variable {n : ℕ} {L : MatrixSumStruct n}

lemma aux_eq_lem_15111 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma aux_eq_lem_5792 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, aux_eq_lem_15111 h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma aux_sym_1413 (L : MatrixSumStruct n) (P Q : aux_sym_5046 n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : aux_sym_3583 n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : aux_sym_5046 n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := aux_sym_8406 (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (aux_sym_5046 n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ aux_sym_5248 L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ aux_sym_5248 L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : aux_sym_5046 n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem aux_sym_1338 (u1 : aux_sym_4540) : auxDef_731 := by
  intro aux_sym_5608 D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_3431
  have aux_sym_8030 : ∀ v ∈ c.Ω, AuxNs5896 ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.aux_sym_5420.1 v h)
  have dl : ∀ (Λ : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      aux_sym_1133 ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.aux_sym_5420.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.aux_sym_6532 (c.pt v), ⟨fun i j v h => (aux_sym_8030 v h).smul 2 i j,
    fun i j v h => ((AuxNs5896.const _).mul ((AuxNs5896.const 1).add ((aux_sym_8030 v h).aux_sym_273.smul 2))).aux_sym_191 i j⟩,
    fun v h => ⟨(aux_mem_lem_2691 (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (aux_sym_3431.1 γ 0).2, fun _ => rfl⟩
  · have y := aux_mem_lem_2691 (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := aux_iff_lem_462.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • aux_sym_9261 D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (AuxNs5896.const _).mul (aux_sym_8030 v h) i j) fun i j v h => aux_sym_8030 v h i j).2 v h w
    rw [show aux_sym_1133 ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (aux_sym_5248 D.L ℝ) v h w,
      show aux_sym_1133 ℝ (fun v => ((-2 : ℝ) • aux_sym_9261 D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • aux_sym_9261 D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ aux_sym_5248 D.L ℝ) v h w] at e1
    have e2 : aux_sym_1133 ℝ (fun v => D.aux_sym_6532 (c.pt v)) v w =
        aux_sym_1133 ℝ (fun v => ((-2 : ℝ) • aux_sym_9261 D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.aux_sym_6532 (c.pt v)) = fun v => -aux_sym_9261 D.L ℝ + ((-2 : ℝ) • aux_sym_9261 D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [AuxStruct54.aux_sym_6532, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • aux_sym_9261 D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : aux_sym_5046 D.n ℝ) i j) ((-aux_sym_9261 D.L ℝ) i j)) w
    have aux_sym_7858 : aux_sym_1133 ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • aux_sym_5248 D.L ℝ _ :=
      dl ((2 : ℝ) • aux_sym_5248 D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.aux_sym_6532 (c.pt v) * ·) aux_sym_7858).symm)
    rw [c.cr v h, map_neg, ← aux_eq_lem_15803, aux_eq_lem_5927, AuxStruct54.aux_sym_6532, Matrix.mul_smul, neg_mul_neg, mul_assoc (aux_sym_9261 D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), aux_eq_lem_15111 y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), aux_eq_lem_12688 y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), aux_eq_lem_15111 y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := aux_lem_7335 γ.2
    rw [aux_eq_lem_5262 γ h]
    change (aux_sym_3459 (ρ γ))ᵀ * D.aux_sym_6532 (c.pt (a γ v)) * aux_sym_3459 (ρ γ) = D.aux_sym_6532 (c.pt v)
    rw [(aux_sym_3431.1 γ v).1, (aux_sym_3431.1 γ v).2, (c.bij.2 _ (aux_sym_9938 g (c.bij.1 v h).1)).2.1]
    change (aux_sym_7426 ℝ γ.1)ᵀ * -(aux_sym_9261 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (aux_sym_7426 ℝ γ.1 *ᵥ c.pt v) ^ 2)) * aux_sym_7426 ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (aux_sym_7426 ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (aux_eq_lem_13218 g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, aux_eq_lem_15457 g, AuxStruct54.aux_sym_6532,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := aux_sym_5608 D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr aux_sym_10587 (fun u hu => (aux_sym_378 c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (aux_lem_31147 c (m hu)).symm)
    obtain ⟨A, aux_sym_2105, hA⟩ := aux_sym_1413 D.L (-aux_sym_9261 D.L ℝ) 1
    obtain ⟨B, aux_sym_9577, hB⟩ := aux_sym_1413 D.L (-1) (aux_sym_9261 D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := aux_mem_lem_2691 (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * aux_sym_10288 u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (aux_sym_95 hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.aux_sym_6532 (c.pt (β u)) i j| ≤ _ ∧ |(D.aux_sym_6532 (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (aux_sym_9261 D.L ℝ)⁻¹) (by
      rw [AuxStruct54.aux_sym_6532, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_7 D.mem).isUnit,
        aux_eq_lem_5792 y]), AuxStruct54.aux_sym_6532, ← neg_mul, ← mul_one (-aux_sym_9261 D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ}

lemma aux_mem_lem_1057 (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 u ∈ aux_sym_4713 U) : ∀ u ∈ aux_sym_4713 U, ad D.L ℝ y *ᵥ u ∈ aux_sym_4713 U := fun _ hu =>
  (Submodule.span_le (p := (aux_sym_4713 U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma aux_lem_2731 (h : D.aux_sym_5787 U y) (hx : x ∈ D.aux_sym_179 U y) : D.aux_sym_5787 U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (aux_sym_8218 u) *ᵥ (x - y) ∈ aux_sym_4713 U := aux_mem_lem_1057 (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [aux_sym_8218, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, aux_eq_lem_10312 _ x, aux_eq_lem_10312 _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma aux_le_lem_9829 (hy : y ∈ D.X) (h : D.aux_sym_5787 U x) : D.aux_sym_5355 U y ≤ D.aux_sym_5355 U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := aux_sym_4713 U ⊓ D.pp y) (q := aux_sym_4713 U ⊓ D.pp x) fun u hu => ⟨aux_mem_lem_1057 h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (aux_mem_lem_2691 h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (aux_mem_lem_2691 hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, aux_eq_lem_15111 (aux_mem_lem_2691 hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem aux_sym_10594 (aux_sym_6753 : auxDef_11976) : auxDef_879 := by
  intro D U y t₀ aux_sym_8474 h₀ aux_sym_9307 ev
  obtain ⟨c, -⟩ := aux_sym_6753 D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 aux_sym_8474.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.aux_sym_5420.1 _ (c.bij.2 _ (aux_sym_8474.2.1 t ht)).1).comp_of_eq ((aux_sym_378 F _).comp (a1 t ht)).restrictScalars
      (hF _ (aux_sym_8474.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (aux_sym_8474.2.1 t ht))).trans (c.bij.2 _ (aux_sym_8474.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ aux_sym_4713 U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (aux_sym_378 φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := aux_lem_2731 aux_sym_9307 ⟨aux_sym_8474.2.1 0 z, w 0 z⟩
  exact ⟨n0, (aux_le_lem_9829 n0.1 aux_sym_9307).antisymm (aux_le_lem_9829 aux_sym_9307.1 n0), fun t ht => ⟨aux_sym_8474.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end aux_sym_6671.aux_sym_298.MatrixSubmoduleNs8
