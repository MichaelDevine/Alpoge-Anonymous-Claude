import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140

variable {k d : ℕ}

private lemma linear_recurrence_lt_of_coeff_lem_2 (b : Fin d → ℂ) (n : ℕ) :
    (coeff_le_lem_2 b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [coeff_le_lem_2, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < d
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp [h, h.ne]
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (Fin.ext hn.symm) hi
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro i _
      simp only [ite_eq_right_iff]
      intro hn
      exact absurd (hn ▸ i.2) h

private lemma coeff_nat_deg_lt_lem (b : Fin d → ℂ) : (coeff_le_lem_2 b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [linear_recurrence_lt_of_coeff_lem_2, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [linear_recurrence_lt_of_coeff_lem_2]

private lemma linear_recurrence_eq_lem_768 (κ : ℂ) (u : Plane k d) :
    coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ u).2 = (coeff_le_lem_2 u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, coeff_nat_deg_lt_lem, linear_recurrence_lt_of_coeff_lem_2, linear_recurrence_lt_of_coeff_lem_2]
  split_ifs with h h'
  · simp only [Plane.tensorLiouvilleDef_6]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma nat_deg_eq_lem_136 (u : Plane k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold Plane.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [Plane.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma poly_eq_lem_298 (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma linear_recurrence_eq_lem_340 (κ T Z : ℂ) (u : Plane k d) :
    eval (κ ^ (k + 1) * Z) ((Plane.tensorLiouvilleDef_6 κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [Plane.F, Plane.tensorLiouvilleDef_6, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => poly_eq_lem_298 _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma convex_measure_eq_lem_3224 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (T : ℂ) :
    (Plane.tensorLiouvilleDef_6 κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [linear_recurrence_eq_lem_340, scaleRoots_eval_mul, nat_deg_eq_lem_136]

private lemma separable_iff_lem_4 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma linear_recurrence_iff_lem_46 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def linearRecurrenceDef_186 (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma linear_recurrence_eq_lem_412 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    linearRecurrenceDef_186 k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma linear_recurrence_iff_lem_58 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (O : Set ℂ) (z : ℂ × ℂ) :
    linearRecurrenceDef_186 k hκ z ∈ (Plane.tensorLiouvilleDef_6 κ u).polynomial_rings_mem_of_has_deriv_deriv_lem O ↔ z ∈ u.polynomial_rings_mem_of_has_deriv_deriv_lem ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [linear_recurrence_eq_lem_412, Plane.polynomial_rings_mem_of_has_deriv_deriv_lem, Set.mem_ofPred_eq, mem_preimage]
  rw [convex_measure_eq_lem_3224 hκ, separable_iff_lem_4 (pow_ne_zero _ hκ), linear_recurrence_iff_lem_46 (pow_ne_zero _ hκ)]

private lemma linear_recurrence_eq_lem_714 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (O : Set ℂ) :
    (Plane.tensorLiouvilleDef_6 κ u).polynomial_rings_mem_of_has_deriv_deriv_lem O = linearRecurrenceDef_186 k hκ '' u.polynomial_rings_mem_of_has_deriv_deriv_lem ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(linearRecurrenceDef_186 k hκ).symm w, ?_, (linearRecurrenceDef_186 k hκ).apply_symm_apply w⟩
    rw [← linear_recurrence_iff_lem_58 hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (linear_recurrence_iff_lem_58 hκ u O z).2 hz

private lemma norm_eq_lem_220 {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma card_eq_lem_260 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma card_eq_lem_364 (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (card_eq_lem_260 (e.image A)).symm

private lemma linear_recurrence_iff_lem_52 {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have log_height_le_lem_26 : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => div_pos hr hc⟩
    exact ((continuous_id.div_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (· * c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => mul_pos hr hc⟩
    exact ((continuous_id.mul_const c).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    filter_upwards [hmul.eventually h] with r hr
    simpa [mul_div_cancel_right₀ r hc.ne'] using hr
  · intro h
    exact log_height_le_lem_26.eventually h

private lemma linear_recurrence_iff_lem_68 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (β : ℂ) (n : ℕ) :
    (Plane.tensorLiouvilleDef_6 κ u).IsCardEventuallyPred2 (κ ^ k * β) n ↔ u.IsCardEventuallyPred2 β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((Plane.tensorLiouvilleDef_6 κ u).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [linear_recurrence_eq_lem_714 hκ, norm_eq_lem_220 ha, card_eq_lem_364]
  unfold Plane.IsCardEventuallyPred2
  simp only [hcard]
  exact linear_recurrence_iff_lem_52 (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.polynomial_rings_mem_of_has_deriv_deriv_lem (ball β r \ {β}))) = n

private lemma linear_recurrence_eq_lem_730 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (β : ℂ) :
    (coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ u).2).rootMultiplicity (κ ^ k * β) = (coeff_le_lem_2 u.2).rootMultiplicity β := by
  rw [linear_recurrence_eq_lem_768, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma linear_recurrence_iff_lem_12 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) (β : ℂ) :
    (Plane.tensorLiouvilleDef_6 κ u).IsWittSubspaceNeZeroPred14 (κ ^ k * β) ↔ u.IsWittSubspaceNeZeroPred14 β := by
  simp only [Plane.IsWittSubspaceNeZeroPred14, linear_recurrence_iff_lem_68 hκ, linear_recurrence_eq_lem_730 hκ]

private lemma linear_recurrence_iff_lem_88 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) :
    (Plane.tensorLiouvilleDef_6 κ u).PolynomialRingsNs74 ↔ u.PolynomialRingsNs74 := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (linear_recurrence_iff_lem_12 hκ u β).1 (h _)
  · intro h β
    have := (linear_recurrence_iff_lem_12 hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma linear_recurrence_iff_lem_32 {κ : ℂ} (hκ : κ ≠ 0) (u : Plane k d) :
    (Plane.tensorLiouvilleDef_6 κ u).CoreArithmeticNs3170 ↔ u.CoreArithmeticNs3170 := by
  unfold Plane.CoreArithmeticNs3170
  rw [linear_recurrence_iff_lem_88 hκ, linear_recurrence_eq_lem_768, separable_iff_lem_4 (pow_ne_zero _ hκ)]

private lemma linear_recurrence_eq_lem_276 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (linearRecurrenceDef_186 k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma linear_recurrence_eq_of_norm_lem_4 {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma linear_recurrence_eq_of_norm_lem_2 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → Plane k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : Plane.IsFrame v β b) :
    Plane.IsFrame (fun s => Plane.tensorLiouvilleDef_6 κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (linearRecurrenceDef_186 k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have h_le_hyp_5262 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_le_hyp_5262
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ h_le_hyp_5262
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, h_step_hyp_18932, h_le_hyp_8654, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have h_step_hyp_2520 : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have core_arithmetic_prop_lem_2620 : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (h_step_hyp_18932.comp_of_eq core_arithmetic_prop_lem_2620 (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero h_step_hyp_2520 h_le_hyp_8654
  · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s ⟨han, ⟨M, hM⟩, diff_det_eq_of_matrix_lem_6⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (linearRecurrenceDef_186 k h_le_hyp_5262).symm z ∈ (v s).polynomial_rings_mem_of_has_deriv_deriv_lem univ := by
        have := (linear_recurrence_iff_lem_58 h_le_hyp_5262 (v s) univ ((linearRecurrenceDef_186 k h_le_hyp_5262).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have core_arithmetic_prop_lem_2620 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (linearRecurrenceDef_186 k h_le_hyp_5262).symm w.2)) (s, z) := by
        simp only [linear_recurrence_eq_lem_276]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (linearRecurrenceDef_186 k h_le_hyp_5262).symm w.2))
        (han _ hz') core_arithmetic_prop_lem_2620
    · intro z hz
      have hz' : (linearRecurrenceDef_186 k h_le_hyp_5262).symm z ∈ (v s).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β 1) := by
        have := (linear_recurrence_iff_lem_58 h_le_hyp_5262 (v s) (ball (κ ^ k * β) 1) ((linearRecurrenceDef_186 k h_le_hyp_5262).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [linear_recurrence_eq_of_norm_lem_4 hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := convex_measure_eq_lem_3224 h_le_hyp_5262 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, separable_iff_lem_4 hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((Plane.tensorLiouvilleDef_6 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a *
              b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, linear_recurrence_eq_lem_276, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have h_eq_hyp_8270 : (Matrix.of fun a a' : Fin k =>
          ((((Plane.tensorLiouvilleDef_6 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a *
              b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((Plane.tensorLiouvilleDef_6 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a *
              b (s, (linearRecurrenceDef_186 k h_le_hyp_5262).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [h_eq_hyp_8270, diff_det_eq_of_matrix_lem_6 T₀ hsep, linear_recurrence_eq_lem_768, scaleRoots_eval_mul, coeff_nat_deg_lt_lem,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma linear_recurrence_prop_of_norm_lem {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → Plane k d}
    (h : Plane.IsLinearRecurrenceEqPred132 fun s => Plane.tensorLiouvilleDef_6 κ (v s)) : Plane.IsLinearRecurrenceEqPred132 v := by
  have h_le_hyp_5262 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_le_hyp_5262
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, h_step_hyp_47926, h_step_hyp_6248, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (linear_recurrence_iff_lem_68 h_le_hyp_5262 _ _ _).mp h_step_hyp_47926, ?_, fun b hb => ?_⟩
  · exact (linear_recurrence_iff_lem_12 h_le_hyp_5262 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [linear_recurrence_eq_lem_730 h_le_hyp_5262] at h_step_hyp_6248
  · obtain ⟨c, hc, hr⟩ := hsep _ (linear_recurrence_eq_of_norm_lem_2 hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' h_eq_hyp_7932 hnot
    set e := linearRecurrenceDef_186 k h_le_hyp_5262 with he
    have hS : (Plane.tensorLiouvilleDef_6 κ (v 0)).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β₀ r \ {β₀}) := by
      rw [linear_recurrence_eq_lem_714 h_le_hyp_5262, norm_eq_lem_220 ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).polynomial_rings_mem_of_has_deriv_deriv_lem (ball β₀ r \ {β₀}),
        e w ∈ (Plane.tensorLiouvilleDef_6 κ (v 0)).polynomial_rings_mem_of_has_deriv_deriv_lem (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((Plane.tensorLiouvilleDef_6 κ (v 0)).polynomial_rings_mem_of_has_deriv_deriv_lem
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, linear_recurrence_eq_lem_412, h_eq_hyp_7932]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma analytic_eq_lem_20 :
    AnalyticOnNhd ℂ (fun w : ℂ × Plane k d => Plane.tensorLiouvilleDef_6 w.1 w.2) univ := by
  intro w _
  simp only [Plane.tensorLiouvilleDef_6]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma convex_measure_eq_lem_7410 (u : Plane k d) : Plane.tensorLiouvilleDef_6 1 u = u := by
  exact Prod.ext (funext fun p => by simp [Plane.tensorLiouvilleDef_6]) (funext fun i => by simp [Plane.tensorLiouvilleDef_6])

private lemma core_arithmetic_lt_lem_326 (κ κ' : ℂ) (u : Plane k d) :
    Plane.tensorLiouvilleDef_6 (κ' * κ) u = Plane.tensorLiouvilleDef_6 κ' (Plane.tensorLiouvilleDef_6 κ u) := by
  exact Prod.ext (funext fun p => by simp only [Plane.tensorLiouvilleDef_6]; ring)
    (funext fun i => by simp only [Plane.tensorLiouvilleDef_6]; ring)

private lemma prod_mem_lem_12 {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma prod_eq_lem_70 (κ : ℂ) (u : Plane k d) (y : Fin d → ℂ)
    (hy : coeff_le_lem_2 u.2 = ∏ i, (X - C (y i))) : coeff_le_lem_2 (Plane.tensorLiouvilleDef_6 κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [linear_recurrence_eq_lem_768, hy, prod_mem_lem_12]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem PolynomialRingsNs420 : IsCoreArithmeticEqPred2002 := fun _ k d =>
  ⟨analytic_eq_lem_20, fun u κ => ⟨convex_measure_eq_lem_7410 u, fun κ' => core_arithmetic_lt_lem_326 κ κ' u,
    fun y hy => prod_eq_lem_70 κ u y hy,
    fun hκ => ⟨fun T => by rw [convex_measure_eq_lem_3224 hκ, separable_iff_lem_4 (pow_ne_zero _ hκ)],
      linear_recurrence_iff_lem_88 hκ u, linear_recurrence_iff_lem_32 hκ u⟩,
    fun hκ _ h => linear_recurrence_prop_of_norm_lem hκ h⟩⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
