import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs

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

private lemma analytic_eq_lem_44 (hS : LinearRecurrenceNs140.PolynomialRingsStruct76) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × LinearRecurrenceNs90 k d n => w.2.tensorLiouvilleDef_6 w.1) univ := by
  intro w _
  simp only [LinearRecurrenceNs90.tensorLiouvilleDef_6]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × Plane k d => Plane.tensorLiouvilleDef_6 p.1 p.2)
      (f := fun w : ℂ × LinearRecurrenceNs90 k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × LinearRecurrenceNs90 k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem linear_recurrence_eq_lem_966 : IsCoreArithmeticEqPred1572 := fun C k d n => by
  have hS := C.val_fld_3660
  refine ⟨analytic_eq_lem_44 hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [LinearRecurrenceNs90.tensorLiouvilleDef_6])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [LinearRecurrenceNs90.tensorLiouvilleDef_6]; ring) (by simp only [LinearRecurrenceNs90.tensorLiouvilleDef_6]; ring))
  · have h_eq_hyp_9320 := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr h_eq_hyp_9320.2.1 ((linearRecurrenceDef_186 k hκ).injective.of_comp_iff u.2),
      and_congr h_eq_hyp_9320.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr h_eq_hyp_9320.2.1 (forall_congr' fun i => h_eq_hyp_9320.1 (u.2 i).1)⟩
    have h := linear_recurrence_iff_lem_58 hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have h_le_hyp_5262 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) core_arithmetic_eq_lem_15176.1,
      fun i h => core_arithmetic_eq_lem_15176.2 i ((linear_recurrence_iff_lem_12 h_le_hyp_5262 _ _).2 h)⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
