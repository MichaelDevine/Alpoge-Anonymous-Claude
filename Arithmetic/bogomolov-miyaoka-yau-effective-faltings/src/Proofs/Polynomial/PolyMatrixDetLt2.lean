import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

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

private lemma iff_of_complex_lem_104 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) :
    (AuxNs1909.aux_sym_226 κ u).AuxNs285 ↔ u.AuxNs285 := by
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ hκ
  constructor
  · intro h β
    exact (iff_of_complex_lem_20 hκ u β).1 (h _)
  · intro h β
    have := (iff_of_complex_lem_20 hκ u (β / κ ^ k)).2 (h _)
    rwa [mul_div_cancel₀ _ ha] at this

private lemma iff_of_complex_lem_28 {κ : ℂ} (hκ : κ ≠ 0) (u : AuxNs1909 k d) :
    (AuxNs1909.aux_sym_226 κ u).aux_sym_8606 ↔ u.aux_sym_8606 := by
  unfold AuxNs1909.aux_sym_8606
  rw [iff_of_complex_lem_104 hκ, eq_of_complex_lem_837, iff_of_poly_complex_lem_4 (pow_ne_zero _ hκ)]

private lemma eq_of_complex_lem_282 {κ : ℂ} (hκ : κ ≠ 0) (z : ℂ × ℂ) :
    (complexContinuousDef_7 k hκ).symm z = ((κ ^ k)⁻¹ * z.1, (κ ^ (k + 1))⁻¹ * z.2) := rfl

private lemma dist_eq_of_complex_norm_lem {a : ℂ} (ha : ‖a‖ = 1) (β : ℂ) (r : ℝ) :
    (a * ·) ⁻¹' ball (a * β) r = ball β r := by
  ext T
  simp only [mem_preimage, mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul]

private lemma of_complex_norm_lem_34 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → AuxNs1909 k d} {β : ℂ}
    {b : ℂ × ℂ × ℂ → Fin k → ℂ} (hb : AuxNs1909.AuxNs564 v β b) :
    AuxNs1909.AuxNs564 (fun s => AuxNs1909.aux_sym_226 κ (v s)) (κ ^ k * β)
      (fun w => b (w.1, (complexContinuousDef_7 k (norm_ne_zero_iff.mp (hκ ▸ one_ne_zero))).symm w.2)) := by
  have h_step_18868 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_step_18868
  have hb' : κ ^ (k + 1) ≠ 0 := pow_ne_zero _ h_step_18868
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨χ, h_step_16723, h_step_30991, aux_sym_398⟩ := hb
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq ((κ ^ k) ^ d)⁻¹ two_pos
  have h_step_2164 : ω ≠ 0 := by
    rintro rfl
    exact inv_ne_zero (pow_ne_zero d ha) (by simpa using hω.symm)
  have hβ : κ ^ k * β / κ ^ k = β := by field_simp
  refine ⟨fun w => ω * χ (w.1, w.2 / κ ^ k), ?_, ?_, ?_⟩
  · have aux_sym_7472 : ContinuousAt (fun w : ℂ × ℂ => (w.1, w.2 / κ ^ k)) (0, κ ^ k * β) := by fun_prop
    exact continuousAt_const.mul (h_step_16723.comp_of_eq aux_sym_7472 (by simp only [hβ]))
  · simpa only [hβ] using mul_ne_zero h_step_2164 h_step_30991
  · filter_upwards [aux_sym_398] with s ⟨han, ⟨M, hM⟩, aux_sym_6395⟩
    refine ⟨?_, ⟨M, ?_⟩, ?_⟩
    · intro z hz
      have hz' : (complexContinuousDef_7 k h_step_18868).symm z ∈ (v s).aux_sym_5632 univ := by
        have := (iff_of_complex_lem_58 h_step_18868 (v s) univ ((complexContinuousDef_7 k h_step_18868).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [preimage_univ] at this
      have aux_sym_7472 : AnalyticAt ℂ (fun w : ℂ × ℂ × ℂ => (w.1, (complexContinuousDef_7 k h_step_18868).symm w.2)) (s, z) := by
        simp only [eq_of_complex_lem_282]
        exact analyticAt_fst.prod ((analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)).prod
          (analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)))
      exact AnalyticAt.comp (g := b) (f := fun w : ℂ × ℂ × ℂ => (w.1, (complexContinuousDef_7 k h_step_18868).symm w.2))
        (han _ hz') aux_sym_7472
    · intro z hz
      have hz' : (complexContinuousDef_7 k h_step_18868).symm z ∈ (v s).aux_sym_5632 (ball β 1) := by
        have := (iff_of_complex_lem_58 h_step_18868 (v s) (ball (κ ^ k * β) 1) ((complexContinuousDef_7 k h_step_18868).symm z)).mp
          (by rwa [Homeomorph.apply_symm_apply])
        rwa [dist_eq_of_complex_norm_lem hna] at this
      exact hM _ hz'
    · intro T hT
      obtain ⟨T₀, rfl⟩ : ∃ T₀, T = κ ^ k * T₀ := ⟨T / κ ^ k, by field_simp⟩
      have hF := aux_sym_4900 h_step_18868 (v s) T₀
      have hsep : ((v s).F T₀).Separable := by
        rwa [hF, iff_of_poly_complex_lem_4 hb'] at hT
      have hsum : ∀ a a' : Fin k,
          ((((AuxNs1909.aux_sym_226 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a *
              b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a').sum) =
          ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        intro a a'
        rw [hF, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr hb'), Multiset.map_map]
        congr 2
        ext Y
        simp only [Function.comp_apply, eq_of_complex_lem_282, inv_mul_cancel_left₀ ha,
          inv_mul_cancel_left₀ hb']
      have h_step_47478 : (Matrix.of fun a a' : Fin k =>
          ((((AuxNs1909.aux_sym_226 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a *
              b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a').sum)) =
          Matrix.of fun a a' : Fin k => ((((v s).F T₀).roots.map fun Y => b (s, T₀, Y) a * b (s, T₀, Y) a').sum) := by
        ext a a'
        exact hsum a a'
      show (Matrix.of fun a a' : Fin k =>
          ((((AuxNs1909.aux_sym_226 κ (v s)).F (κ ^ k * T₀)).roots.map fun Y =>
            b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a *
              b (s, (complexContinuousDef_7 k h_step_18868).symm (κ ^ k * T₀, Y)) a').sum)).det =
        (aux_decl_332 (AuxNs1909.aux_sym_226 κ (v s)).2).eval (κ ^ k * T₀) * (ω * χ (s, κ ^ k * T₀ / κ ^ k)) ^ 2
      rw [h_step_47478, aux_sym_6395 T₀ hsep, eq_of_complex_lem_837, scaleRoots_eval_mul, poly_eq_of_complex_lem_7,
        mul_div_cancel_left₀ _ ha, mul_pow, hω]
      field_simp

private lemma of_complex_norm_lem_10 {κ : ℂ} (hκ : ‖κ‖ = 1) {v : ℂ → AuxNs1909 k d}
    (h : AuxNs1909.complexDef_341 fun s => AuxNs1909.aux_sym_226 κ (v s)) : AuxNs1909.complexDef_341 v := by
  have h_step_18868 : κ ≠ 0 := norm_ne_zero_iff.mp (hκ ▸ one_ne_zero)
  have ha : κ ^ k ≠ 0 := pow_ne_zero _ h_step_18868
  have hna : ‖κ ^ k‖ = 1 := by rw [norm_pow, hκ, one_pow]
  obtain ⟨β, n, hnorm, h_step_42392, h_step_5457, hsep⟩ := h
  obtain ⟨β₀, rfl⟩ : ∃ β₀, β = κ ^ k * β₀ := ⟨β / κ ^ k, by field_simp⟩
  refine ⟨β₀, n, fun β' hβ' => ?_, (iff_of_complex_lem_77 h_step_18868 _ _ _).mp h_step_42392, ?_, fun b hb => ?_⟩
  · exact (iff_of_complex_lem_20 h_step_18868 _ _).mp (hnorm _ fun h => hβ' (mul_left_cancel₀ ha h))
  · rwa [eq_of_complex_lem_790 h_step_18868] at h_step_5457
  · obtain ⟨c, hc, hr⟩ := hsep _ (of_complex_norm_lem_34 hκ hb)
    refine ⟨c, hc, ?_⟩
    filter_upwards [hr] with r hr z hz z' hz' h_step_45611 hnot
    set e := complexContinuousDef_7 k h_step_18868 with he
    have hS : (AuxNs1909.aux_sym_226 κ (v 0)).aux_sym_5632 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) =
        e '' (v 0).aux_sym_5632 (ball β₀ r \ {β₀}) := by
      rw [eq_of_complex_lem_779 h_step_18868, dist_norm_eq_of_complex_lem_2 ha, hna, div_one]
    have hmem : ∀ w ∈ (v 0).aux_sym_5632 (ball β₀ r \ {β₀}),
        e w ∈ (AuxNs1909.aux_sym_226 κ (v 0)).aux_sym_5632 (ball (κ ^ k * β₀) r \ {κ ^ k * β₀}) :=
      fun w hw => hS ▸ mem_image_of_mem e hw
    have hout : e z' ∉ connectedComponentIn ((AuxNs1909.aux_sym_226 κ (v 0)).aux_sym_5632
        (ball (κ ^ k * β₀) r \ {κ ^ k * β₀})) (e z) := by
      rw [hS, ← Homeomorph.image_connectedComponentIn e hz]
      rintro ⟨w, hw, hwe⟩
      exact hnot (e.injective hwe ▸ hw)
    have key := hr (e z) (hmem z hz) (e z') (hmem z' hz')
      (by simp only [he, eq_of_complex_lem_439, h_step_45611]) hout
    simpa only [Homeomorph.symm_apply_apply] using key

private lemma complex_lem_150 :
    AnalyticOnNhd ℂ (fun w : ℂ × AuxNs1909 k d => AuxNs1909.aux_sym_226 w.1 w.2) univ := by
  intro w _
  simp only [AuxNs1909.aux_sym_226]
  refine AnalyticAt.prod ?_ ?_
  · rw [analyticAt_pi_iff]
    intro p
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj p).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)
  · rw [analyticAt_pi_iff]
    intro i
    exact (analyticAt_fst.pow _).mul (((ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt w)

private lemma aux_eq_lem_15952 (u : AuxNs1909 k d) : AuxNs1909.aux_sym_226 1 u = u := by
  exact Prod.ext (funext fun p => by simp [AuxNs1909.aux_sym_226]) (funext fun i => by simp [AuxNs1909.aux_sym_226])

private lemma aux_eq_lem_6447 (κ κ' : ℂ) (u : AuxNs1909 k d) :
    AuxNs1909.aux_sym_226 (κ' * κ) u = AuxNs1909.aux_sym_226 κ' (AuxNs1909.aux_sym_226 κ u) := by
  exact Prod.ext (funext fun p => by simp only [AuxNs1909.aux_sym_226]; ring)
    (funext fun i => by simp only [AuxNs1909.aux_sym_226]; ring)

private lemma prod_eq_of_poly_complex_lem {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (r : ℂ) :
    (∏ i ∈ s, f i).scaleRoots r = ∏ i ∈ s, (f i).scaleRoots r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih]

private lemma prod_eq_of_complex_lem_4 (κ : ℂ) (u : AuxNs1909 k d) (y : Fin d → ℂ)
    (hy : aux_decl_332 u.2 = ∏ i, (X - C (y i))) : aux_decl_332 (AuxNs1909.aux_sym_226 κ u).2 = ∏ i, (X - C (κ ^ k * y i)) := by
  rw [eq_of_complex_lem_837, hy, prod_eq_of_poly_complex_lem]
  exact Finset.prod_congr rfl fun i _ => by rw [X_sub_C_scaleRoots, mul_comm]

theorem AuxNs1329 : auxDef_9471 := fun _ k d =>
  ⟨complex_lem_150, fun u κ => ⟨aux_eq_lem_15952 u, fun κ' => aux_eq_lem_6447 κ κ' u,
    fun y hy => prod_eq_of_complex_lem_4 κ u y hy,
    fun hκ => ⟨fun T => by rw [aux_sym_4900 hκ, iff_of_poly_complex_lem_4 (pow_ne_zero _ hκ)],
      iff_of_complex_lem_104 hκ u, iff_of_complex_lem_28 hκ u⟩,
    fun hκ _ h => of_complex_norm_lem_10 hκ h⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779
