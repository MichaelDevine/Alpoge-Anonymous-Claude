import Proofs.General.AuxDefs29

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449

variable {k d : ℕ}

private lemma coeff_of_complex_lem (b : Fin d → ℂ) (n : ℕ) :
    (aux_decl_332 b).coeff n = if h : n < d then b ⟨n, h⟩ else if n = d then 1 else 0 := by
  simp only [aux_decl_332, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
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

private lemma poly_eq_of_complex_lem_7 (b : Fin d → ℂ) : (aux_decl_332 b).natDegree = d := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have h1 : ¬N < d := by omega
    have h2 : N ≠ d := by omega
    simp [coeff_of_complex_lem, h1, h2]
  · apply le_natDegree_of_ne_zero
    simp [coeff_of_complex_lem]

private lemma eq_of_complex_lem_837 (κ : ℂ) (u : AuxNs1909 k d) :
    aux_decl_332 (AuxNs1909.aux_sym_226 κ u).2 = (aux_decl_332 u.2).scaleRoots (κ ^ k) := by
  ext n
  rw [coeff_scaleRoots, poly_eq_of_complex_lem_7, coeff_of_complex_lem, coeff_of_complex_lem]
  split_ifs with h h'
  · simp only [AuxNs1909.aux_sym_226]
    rw [← pow_mul]
    ring
  · simp [h']
  · simp

private lemma poly_eq_of_complex_lem_6 (u : AuxNs1909 k d) (T : ℂ) : (u.F T).natDegree = k := by
  have hle : (u.F T).natDegree ≤ k := by
    unfold AuxNs1909.F
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le _) (by simp))) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
      (natDegree_C_mul_X_pow_le _ _).trans p.1.2.is_lt.le
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
    simp only [AuxNs1909.F, coeff_add, coeff_sub, coeff_X_pow_self, coeff_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun p _ => by simp [p.1.2.is_lt.ne']]
    simp [hk.ne']

private lemma aux_eq_lem_14538 (κ x T Z : ℂ) {a b e : ℕ} (h : e + (a * k + b * (k + 1)) = k * (k + 1)) :
    κ ^ e * x * (κ ^ k * T) ^ a * (κ ^ (k + 1) * Z) ^ b = (κ ^ (k + 1)) ^ k * (x * T ^ a * Z ^ b) := by
  rw [← pow_mul, mul_comm (k + 1) k, ← h]
  ring

private lemma eval_eq_of_complex_lem_6 (κ T Z : ℂ) (u : AuxNs1909 k d) :
    eval (κ ^ (k + 1) * Z) ((AuxNs1909.aux_sym_226 κ u).F (κ ^ k * T)) = (κ ^ (k + 1)) ^ k * eval Z (u.F T) := by
  simp only [AuxNs1909.F, AuxNs1909.aux_sym_226, eval_add, eval_sub, eval_pow, eval_X, eval_C,
    eval_finsetSum, eval_mul]
  rw [mul_add ((κ ^ (k + 1)) ^ k), Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun p _ => aux_eq_lem_14538 _ _ _ _ (Nat.sub_add_cancel p.2.le)

private lemma aux_sym_4900 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (T : ℂ) :
    (AuxNs1909.aux_sym_226 κ u).F (κ ^ k * T) = (u.F T).scaleRoots (κ ^ (k + 1)) := by
  refine Polynomial.funext fun W => ?_
  obtain ⟨Z, rfl⟩ : ∃ Z, W = κ ^ (k + 1) * Z := ⟨W / κ ^ (k + 1), by field_simp⟩
  rw [eval_eq_of_complex_lem_6, scaleRoots_eval_mul, poly_eq_of_complex_lem_6]

private lemma iff_of_poly_complex_lem_4 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) :
    (p.scaleRoots s).Separable ↔ p.Separable := by
  by_cases hp : p = 0
  · subst hp
    simp
  have hq : p.scaleRoots s ≠ 0 := scaleRoots_ne_zero hp s
  rw [← nodup_roots_iff_of_splits hq (IsAlgClosed.splits _),
    ← nodup_roots_iff_of_splits hp (IsAlgClosed.splits _), roots_scaleRoots _ (IsUnit.mk0 _ hs)]
  exact Multiset.nodup_map_iff_of_injective (mul_right_injective₀ hs)

private lemma iff_of_poly_complex_lem_3 {p : ℂ[X]} {s : ℂ} (hs : s ≠ 0) (Y : ℂ) :
    (p.scaleRoots s).IsRoot (s * Y) ↔ p.IsRoot Y := by
  simp [IsRoot, scaleRoots_eval_mul, hs]

private def complexContinuousDef_7 (k : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  (Homeomorph.mulLeft₀ (κ ^ k) (pow_ne_zero _ hκ)).prodCongr
    (Homeomorph.mulLeft₀ (κ ^ (k + 1)) (pow_ne_zero _ hκ))

private lemma eq_of_complex_lem_439 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    complexContinuousDef_7 k hκ z = (κ ^ k * z.1, κ ^ (k + 1) * z.2) := rfl

private lemma iff_of_complex_lem_58 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (O : Set ℂ) (z : ℂ × ℂ) :
    complexContinuousDef_7 k hκ z ∈ (AuxNs1909.aux_sym_226 κ u).aux_sym_5632 O ↔ z ∈ u.aux_sym_5632 ((κ ^ k * ·) ⁻¹' O) := by
  obtain ⟨T, Y⟩ := z
  simp only [eq_of_complex_lem_439, AuxNs1909.aux_sym_5632, Set.mem_ofPred_eq, mem_preimage]
  rw [aux_sym_4900 hκ, iff_of_poly_complex_lem_4 (pow_ne_zero _ hκ), iff_of_poly_complex_lem_3 (pow_ne_zero _ hκ)]

private lemma eq_of_complex_lem_779 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (O : Set ℂ) :
    (AuxNs1909.aux_sym_226 κ u).aux_sym_5632 O = complexContinuousDef_7 k hκ '' u.aux_sym_5632 ((κ ^ k * ·) ⁻¹' O) := by
  ext w
  constructor
  · intro hw
    refine ⟨(complexContinuousDef_7 k hκ).symm w, ?_, (complexContinuousDef_7 k hκ).apply_symm_apply w⟩
    rw [← iff_of_complex_lem_58 hκ, Homeomorph.apply_symm_apply]
    exact hw
  · rintro ⟨z, hz, rfl⟩
    exact (iff_of_complex_lem_58 hκ u O z).2 hz

private lemma dist_norm_eq_of_complex_lem_2 {a : ℂ} (ha : a ≠ 0) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' (ball (a * β) r \ {a * β}) = ball β (r / ‖a‖) \ {β} := by
  ext T
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  simp only [mem_preimage, Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, ← mul_sub, norm_mul,
    mul_right_inj' ha, lt_div_iff₀ ha', mul_comm ‖a‖]

private lemma card_eq_lem_73 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr ⟨h.continuous.connectedComponentsMap, h.symm.continuous.connectedComponentsMap,
    fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, h.apply_symm_apply]

private lemma card_eq_of_complex_lem_2 (e : ℂ × ℂ ≃ₜ ℂ × ℂ) (A : Set (ℂ × ℂ)) :
    Nat.card (ConnectedComponents (e '' A)) = Nat.card (ConnectedComponents A) :=
  (card_eq_lem_73 (e.image A)).symm

private lemma eventually_nhds_iff_lem {c : ℝ} (hc : 0 < c) (P : ℝ → Prop) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), P (r / c)) ↔ ∀ᶠ r in 𝓝[>] (0 : ℝ), P r := by
  have aux_sym_2075 : Tendsto (· / c) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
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
    exact aux_sym_2075.eventually h

private lemma iff_of_complex_lem_77 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (β : ℂ) (n : ℕ) :
    (AuxNs1909.aux_sym_226 κ u).complexEventuallyNhdsDef_29 (κ ^ k * β) n ↔ u.complexEventuallyNhdsDef_29 β n := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  have hcard : ∀ r : ℝ, Nat.card (ConnectedComponents ((AuxNs1909.aux_sym_226 κ u).aux_sym_5632 (ball (κ ^ k * β) r \ {κ ^ k * β}))) =
      Nat.card (ConnectedComponents (u.aux_sym_5632 (ball β (r / ‖κ ^ k‖) \ {β}))) := by
    intro r
    rw [eq_of_complex_lem_779 hκ, dist_norm_eq_of_complex_lem_2 ha, card_eq_of_complex_lem_2]
  unfold AuxNs1909.complexEventuallyNhdsDef_29
  simp only [hcard]
  exact eventually_nhds_iff_lem (norm_pos_iff.mpr ha) fun r =>
    Nat.card (ConnectedComponents (u.aux_sym_5632 (ball β r \ {β}))) = n

private lemma eq_of_complex_lem_790 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (β : ℂ) :
    (aux_decl_332 (AuxNs1909.aux_sym_226 κ u).2).rootMultiplicity (κ ^ k * β) = (aux_decl_332 u.2).rootMultiplicity β := by
  rw [eq_of_complex_lem_837, Polynomial.rootMultiplicity_scaleRoots]
  exact IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (pow_ne_zero k hκ)

private lemma iff_of_complex_lem_20 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) (β : ℂ) :
    (AuxNs1909.aux_sym_226 κ u).auxDef_3065 (κ ^ k * β) ↔ u.auxDef_3065 β := by
  simp only [AuxNs1909.auxDef_3065, iff_of_complex_lem_77 hκ, eq_of_complex_lem_790 hκ]

private lemma complex_lem_313 (hS : AuxNs5779.auxDef_1866) (k d n : ℕ) :
    AnalyticOnNhd ℂ (fun w : ℂ × AuxNs3673 k d n => w.2.aux_sym_226 w.1) univ := by
  intro w _
  simp only [AuxNs3673.aux_sym_226]
  refine AnalyticAt.prod ?_ ?_
  · exact AnalyticAt.comp (g := fun p : ℂ × AuxNs1909 k d => AuxNs1909.aux_sym_226 p.1 p.2)
      (f := fun w : ℂ × AuxNs3673 k d n => (w.1, w.2.1)) ((hS k d).1 _ (mem_univ _))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · rw [analyticAt_pi_iff]
    intro i
    have hi : AnalyticAt ℂ (fun w : ℂ × AuxNs3673 k d n => w.2.2 i) w :=
      analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_snd) i
    exact ((analyticAt_fst.pow _).mul (analyticAt_fst.comp hi)).prod ((analyticAt_fst.pow _).mul (analyticAt_snd.comp hi))

theorem aux_lem_31883 : auxDef_7422 := fun C k d n => by
  have hS := C.aux_sym_6109
  refine ⟨complex_lem_313 hS k d n, fun u κ => ⟨?_, fun κ' => ?_, fun hκ => ?_, fun hκ v aux_sym_6589 => ?_⟩⟩
  · exact Prod.ext ((hS k d).2 u.1 1).1 (funext fun i => by simp [AuxNs3673.aux_sym_226])
  · exact Prod.ext (((hS k d).2 u.1 κ).2.1 κ')
      (funext fun i => Prod.ext (by simp only [AuxNs3673.aux_sym_226]; ring) (by simp only [AuxNs3673.aux_sym_226]; ring))
  · have h_step_53332 := ((hS k d).2 u.1 κ).2.2.2.1 hκ
    refine ⟨and_congr h_step_53332.2.1 ((complexContinuousDef_7 k hκ).injective.of_comp_iff u.2),
      and_congr h_step_53332.2.2 (and_congr (forall_congr' fun i => ?_)
        ((mul_right_injective₀ (pow_ne_zero k hκ)).of_comp_iff fun i => (u.2 i).1)),
      imp_congr h_step_53332.2.1 (forall_congr' fun i => h_step_53332.1 (u.2 i).1)⟩
    have h := iff_of_complex_lem_58 hκ u.1 univ (u.2 i)
    rwa [preimage_univ] at h
  · have h_step_18868 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
    exact ⟨((hS k d).2 u.1 κ).2.2.2.2 hκ (fun s => (v s).1) aux_sym_6589.1,
      fun i h => aux_sym_6589.2 i ((iff_of_complex_lem_20 h_step_18868 _ _).2 h)⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
