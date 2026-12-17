import Proofs.General.AuxLemmas957

noncomputable section

open Set Filter Topology Metric Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs5779

variable {k d : ℕ}

private def auxDef_7129 (p : AuxStruct7 k) : ℕ := k * (k + 1) - ((p.1.1 : ℕ) * k + (p.1.2 : ℕ) * (k + 1))

private lemma aux_lt_lem_331 (p : AuxStruct7 k) : 0 < auxDef_7129 p := by
  have := p.2
  unfold auxDef_7129
  omega

private lemma aux_eq_lem_10836 (p : AuxStruct7 k) :
    auxDef_7129 p + ((p.1.1 : ℕ) * k + (p.1.2 : ℕ) * (k + 1)) = k * (k + 1) := by
  have := p.2
  unfold auxDef_7129
  omega

private def complexDef_5 (k : ℕ) : Fin k → ℂ := fun j => if (j : ℕ) = 0 then -1 else 0

private def complexSumDef_26 (u : AuxNs1909 k d) (t : ℂ) : Fin k → ℂ :=
  fun j => ∑ p : AuxStruct7 k, if p.1.2 = j then u.1 p * t⁻¹ ^ auxDef_7129 p else 0

private def complexDef_508 (u : AuxNs1909 k d) (t : ℂ) : Fin k → ℂ := complexDef_5 k + complexSumDef_26 u t

private lemma complex_exp_lem_2 (hk : 0 < k) :
    aux_decl_332 (complexDef_5 k) =
      ∏ i : Fin k, (X - C (Complex.exp (2 * Real.pi * Complex.I / k) ^ (i : ℕ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hζ := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  have h := X_pow_sub_C_eq_prod hζ (α := 1) (a := 1) hk (one_pow _)
  simp only [mul_one, map_one] at h
  rw [Finset.prod_range] at h
  rw [← h]
  simp [aux_decl_332, complexDef_5, Fin.sum_univ_succ, sub_eq_add_neg]

private lemma eq_of_complex_lem_41 {t : ℂ} (ht : t ≠ 0) (p : AuxStruct7 k) :
    (t ^ (k + 1)) ^ k * t⁻¹ ^ auxDef_7129 p = (t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1)) ^ (p.1.2 : ℕ) := by
  have h := aux_eq_lem_10836 p
  have h1 : (t ^ (k + 1)) ^ k = t ^ auxDef_7129 p * ((t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1)) ^ (p.1.2 : ℕ)) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    linarith
  rw [h1, mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, one_mul]

private lemma eval_eq_of_complex_lem_9 (hk : 0 < k) (u : AuxNs1909 k d) {t : ℂ} (ht : t ≠ 0) (w : ℂ) :
    (u.F (t ^ k)).eval (t ^ (k + 1) * w) = (t ^ (k + 1)) ^ k * (aux_decl_332 (complexDef_508 u t)).eval w := by
  have hU : ∑ j : Fin k, complexDef_5 k j * w ^ (j : ℕ) = -1 := by
    rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj => by
      simp [complexDef_5, show (j : ℕ) ≠ 0 from fun h => hj (Fin.ext h)]) (by simp)]
    simp [complexDef_5]
  have hP : ∑ j : Fin k, complexSumDef_26 u t j * w ^ (j : ℕ) =
      ∑ p : AuxStruct7 k, u.1 p * t⁻¹ ^ auxDef_7129 p * w ^ (p.1.2 : ℕ) := by
    simp only [complexSumDef_26, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hT : (t ^ k) ^ (k + 1) = (t ^ (k + 1)) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
  simp only [AuxNs1909.F, aux_decl_332, complexDef_508, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum,
    eval_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib, hU, hP, hT]
  have hp : ∀ p : AuxStruct7 k, u.1 p * (t ^ k) ^ (p.1.1 : ℕ) * (t ^ (k + 1) * w) ^ (p.1.2 : ℕ) =
      (t ^ (k + 1)) ^ k * (u.1 p * t⁻¹ ^ auxDef_7129 p * w ^ (p.1.2 : ℕ)) := fun p => by
    rw [mul_pow]
    linear_combination (u.1 p * w ^ (p.1.2 : ℕ)) * (eq_of_complex_lem_41 ht p).symm
  rw [Finset.sum_congr rfl fun p _ => hp p, ← Finset.mul_sum]
  ring

private lemma poly_eq_of_complex_lem_10 (hk : 0 < k) (u : AuxNs1909 k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree < k := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ?_
      refine lt_of_le_of_lt (b := ((k - 1 : ℕ) : WithBot ℕ)) (Finset.sup_le fun p _ => ?_) (by exact_mod_cast (by omega : k - 1 < k))
      exact (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast (by omega : (p.1.2 : ℕ) ≤ k - 1))
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) + ∑ p : AuxStruct7 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [AuxNs1909.F]; ring
  rw [hF]
  refine ⟨monic_X_pow_add hq, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

private lemma norm_lt_of_complex_sum_lem (u : AuxNs1909 k d) {t : ℂ} {η : ℝ} (hη : 0 < η) (ht : 1 < ‖t‖)
    (h : ∑ p, ‖u.1 p‖ < η * ‖t‖) : ‖complexSumDef_26 u t‖ < η := by
  have aux_sym_9449 : 0 < ‖t‖ := one_pos.trans ht
  have hinv : ‖t⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ ht.le
  have hsum : (∑ p, ‖u.1 p‖) * ‖t⁻¹‖ < η := by
    rw [norm_inv, ← div_eq_mul_inv, div_lt_iff₀ aux_sym_9449]; exact h
  refine (pi_norm_lt_iff hη).2 fun j => (lt_of_le_of_lt ?_ hsum)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hinv (aux_lt_lem_331 p).ne')
      (norm_nonneg _)
  · rw [norm_zero]; positivity

private lemma complex_continuous_ne_zero_lem_2 :
    ContinuousOn (fun x : AuxNs1909 k d × ℂ => complexDef_508 x.1 x.2) {x | x.2 ≠ 0} := by
  refine continuousOn_const.add (continuousOn_pi.2 fun j => continuousOn_finsetSum _ fun p _ => ?_)
  by_cases hp : p.1.2 = j
  · simp only [hp, ite_true]
    exact ((continuous_apply p).comp (continuous_fst.comp continuous_fst)).continuousOn.mul
      ((continuousOn_inv₀.comp continuous_snd.continuousOn fun x hx => hx).pow _)
  · simp only [hp, ite_false]
    exact continuousOn_const

private lemma complex_norm_le_lem_169 (hk : 0 < k) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → m ≤ ‖ξ - 1‖ := by
  classical
  set S := (nthRoots k (1 : ℂ)).toFinset.erase 1 with h_step_38171
  have h_step_50922 : ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → ξ ∈ S := fun ξ hξ aux_sym_8036 =>
    Finset.mem_erase.2 ⟨aux_sym_8036, Multiset.mem_toFinset.2 ((mem_nthRoots hk).2 hξ)⟩
  by_cases hS : S.Nonempty
  · obtain ⟨h_step_30717, h_step_17685, aux_sym_2099⟩ := S.exists_min_image (fun ξ => ‖ξ - 1‖) hS
    have h_step_13133 : h_step_30717 ≠ 1 := (Finset.mem_erase.1 h_step_17685).1
    exact ⟨min 1 ‖h_step_30717 - 1‖, lt_min one_pos (norm_pos_iff.2 (sub_ne_zero.2 h_step_13133)), min_le_left _ _,
      fun ξ hξ aux_sym_8036 => (min_le_right _ _).trans (aux_sym_2099 ξ (h_step_50922 ξ hξ aux_sym_8036))⟩
  · exact ⟨1, one_pos, le_rfl, fun ξ hξ aux_sym_8036 => absurd ⟨ξ, h_step_50922 ξ hξ aux_sym_8036⟩ hS⟩

private lemma complex_continuous_le_lem (hR : polyComplexEventuallyDef_2) (hk : 0 < k) :
    ∃ (δ η : ℝ) (r : (Fin k → ℂ) → ℂ), 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < η ∧
      (∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → 4 * δ ≤ ‖ξ - 1‖) ∧ ContinuousOn r (ball (complexDef_5 k) η) ∧
      ∀ c ∈ ball (complexDef_5 k) η, (aux_decl_332 c).IsRoot (r c) ∧ ‖r c - 1‖ < δ := by
  classical
  obtain ⟨m, hm, hm1, hsep⟩ := complex_norm_le_lem_169 hk
  set δ : ℝ := m / 4 with h_step_52427
  have hδ : 0 < δ := by positivity
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with h_step_35449
  have hζ : IsPrimitiveRoot ζ k := Complex.isPrimitiveRoot_exp k hk.ne'
  set y : Fin k → ℂ := fun i => ζ ^ (i : ℕ) with h_step_11123
  set i₀ : Fin k := ⟨0, hk⟩
  have hy₀ : y i₀ = 1 := by simp [h_step_11123, i₀]
  have hex : ∀ (c y' : Fin k → ℂ), aux_decl_332 c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ →
      (aux_decl_332 c).IsRoot (y' i₀) ∧ ‖y' i₀ - 1‖ < δ := by
    intro c y' hc hy'
    refine ⟨?_, ?_⟩
    · rw [hc, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
    · have := norm_le_pi_norm (y' - y) i₀
      rw [Pi.sub_apply, hy₀] at this
      exact this.trans_lt hy'
  have huniq : ∀ (c y' : Fin k → ℂ), aux_decl_332 c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ →
      ∀ z, (aux_decl_332 c).IsRoot z → ‖z - 1‖ < δ → z = y' i₀ := by
    intro c y' hc hy' z hz aux_sym_10234
    rw [hc, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i, -, hi⟩ := hz
    have hzi : z = y' i := by simpa [sub_eq_zero] using hi
    have h_step_18966 : ‖y i - 1‖ < m := by
      have h1 := norm_le_pi_norm (y' - y) i
      rw [Pi.sub_apply] at h1
      calc ‖y i - 1‖ ≤ ‖y i - y' i‖ + ‖y' i - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖y' i - y i‖ + ‖z - 1‖ := by rw [norm_sub_rev, hzi]
        _ < δ + δ := add_lt_add (h1.trans_lt hy') aux_sym_10234
        _ < m := by rw [h_step_52427]; linarith
    have hyi : y i = 1 := by
      by_contra aux_sym_8036
      have aux_sym_5406 : y i ^ k = 1 := by
        simp only [h_step_11123]
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      exact absurd (hsep _ aux_sym_5406 aux_sym_8036) (not_le.2 h_step_18966)
    have aux_sym_8999 : i = i₀ := by
      have hdvd : k ∣ (i : ℕ) := (hζ.pow_eq_one_iff_dvd _).1 hyi
      exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hdvd i.2)
    rw [hzi, aux_sym_8999]
  let r : (Fin k → ℂ) → ℂ := fun c =>
    if h : ∃ z, (aux_decl_332 c).IsRoot z ∧ ‖z - 1‖ < δ then h.choose else 0
  have h_step_42237 : ∀ (c y' : Fin k → ℂ), aux_decl_332 c = ∏ i, (X - C (y' i)) → ‖y' - y‖ < δ → r c = y' i₀ := by
    intro c y' hc hy'
    have h : ∃ z, (aux_decl_332 c).IsRoot z ∧ ‖z - 1‖ < δ := ⟨_, hex c y' hc hy'⟩
    simp only [r, h, ↓reduceDIte]
    exact huniq c y' hc hy' _ h.choose_spec.1 h.choose_spec.2
  have h_step_42453 := (hR k (complexDef_5 k)).2.2.2.2 y (complex_exp_lem_2 hk) δ hδ
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 h_step_42453
  refine ⟨δ, η, r, hδ, by rw [h_step_52427]; linarith, hη, fun ξ hξ aux_sym_8036 => by rw [h_step_52427]; linarith [hsep ξ hξ aux_sym_8036], ?_, ?_⟩
  · intro c hc
    obtain ⟨y', hc', hy'⟩ := hball (mem_ball.1 hc)
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
    have hβ : 0 < min ε (δ - ‖y' - y‖) := lt_min hε (by linarith)
    filter_upwards [(hR k c).2.2.2.2 y' hc' _ hβ] with c' ⟨y'', aux_sym_1661, h_step_23510⟩
    have h_step_18966 : ‖y'' - y‖ < δ := by
      calc ‖y'' - y‖ = ‖(y'' - y') + (y' - y)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖y'' - y'‖ + ‖y' - y‖ := norm_add_le _ _
        _ < (δ - ‖y' - y‖) + ‖y' - y‖ := by linarith [min_le_right ε (δ - ‖y' - y‖)]
        _ = δ := by ring
    rw [h_step_42237 c' y'' aux_sym_1661 h_step_18966, h_step_42237 c y' hc' hy', dist_eq_norm]
    have := norm_le_pi_norm (y'' - y') i₀
    rw [Pi.sub_apply] at this
    exact this.trans_lt (h_step_23510.trans_le (min_le_left _ _))
  · intro c hc
    obtain ⟨y', hc', hy'⟩ := hball (mem_ball.1 hc)
    rw [h_step_42237 c y' hc' hy']
    exact hex c y' hc' hy'

private lemma eq_of_complex_norm_lem_27 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hsep : ∀ ξ : ℂ, ξ ^ k = 1 → ξ ≠ 1 → 4 * δ ≤ ‖ξ - 1‖) {t₁ t₂ w₁ w₂ : ℂ} (h₁ : t₁ ≠ 0)
    (aux_sym_5406 : t₁ ^ k = t₂ ^ k) (hw₁ : ‖w₁ - 1‖ < δ) (hw₂ : ‖w₂ - 1‖ < δ)
    (h : t₁ ^ (k + 1) * w₁ = t₂ ^ (k + 1) * w₂) : t₁ = t₂ := by
  set ξ := t₂ / t₁ with hξ
  have ht₂ : t₂ = ξ * t₁ := by rw [hξ, div_mul_cancel₀ _ h₁]
  have h_step_47841 : ξ ^ k = 1 := by rw [hξ, div_pow, ← aux_sym_5406, div_self (pow_ne_zero _ h₁)]
  have hw : w₁ = ξ * w₂ := by
    rw [ht₂, mul_pow, pow_succ ξ, h_step_47841, one_mul, mul_comm ξ, mul_assoc] at h
    exact mul_left_cancel₀ (pow_ne_zero _ h₁) h
  by_contra aux_sym_8036
  have h_step_28908 : ξ ≠ 1 := fun h' => aux_sym_8036 (by rw [ht₂, h', one_mul])
  have h4 := hsep ξ h_step_47841 h_step_28908
  have aux_sym_8976 : 3 / 4 ≤ ‖w₂‖ := by
    have := norm_sub_norm_le (1 : ℂ) w₂
    rw [norm_one, norm_sub_rev] at this
    linarith
  have aux_sym_10764 : ‖ξ - 1‖ * ‖w₂‖ < 2 * δ := by
    rw [← norm_mul, sub_one_mul, ← hw, show w₁ - w₂ = (w₁ - 1) - (w₂ - 1) by ring]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  nlinarith [norm_nonneg (ξ - 1)]

private lemma complex_eq_of_poly_lem_3 {f : ℂ[X]} (hf : f.Monic) (aux_sym_8921 : f.natDegree = k) {t : ℂ}
    (ht : t ≠ 0) (hk : 0 < k) {g : ℂ → ℂ} (hmaps : MapsTo g {t' | t' ^ k = t ^ k} (f.rootSet ℂ))
    (hinj : InjOn g {t' | t' ^ k = t ^ k}) : f.Separable ∧ BijOn g {t' | t' ^ k = t ^ k} (f.rootSet ℂ) := by
  classical
  set S := (nthRoots k (t ^ k)).toFinset with hS
  have h_step_23686 : (S : Set ℂ) = {t' | t' ^ k = t ^ k} := by
    ext t'; simp [hS, mem_nthRoots hk]
  have hprim := Complex.isPrimitiveRoot_exp k hk.ne'
  have h_step_15706 : S.card = k := by
    rw [hS, Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup (pow_ne_zero k ht)),
      hprim.card_nthRoots]
    split_ifs with h
    · rfl
    · exact absurd ⟨t, rfl⟩ h
  have aux_sym_5102 : f.rootSet ℂ = (f.roots.toFinset : Set ℂ) := by
    simp [rootSet_def, aroots_def]
  rw [← h_step_23686] at hmaps hinj ⊢
  rw [aux_sym_5102] at hmaps ⊢
  have hsub : S.image g ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_coe.1 (hmaps (Finset.mem_coe.2 hx))
  have h_step_27421 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
  have h_step_51188 : f.roots.card ≤ k := aux_sym_8921 ▸ card_roots' f
  have h_step_5657 : (S.image g).card = k := by rw [Finset.card_image_of_injOn hinj, h_step_15706]
  have heq : S.image g = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, hmaps, hinj, ?_⟩
  · rw [← nodup_roots_iff_of_splits hf.ne_zero (IsAlgClosed.splits f),
      ← Multiset.toFinset_card_eq_card_iff_nodup]
    rw [← heq] at h_step_27421 ⊢
    omega
  · intro y hy
    rw [Finset.mem_coe, ← heq, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩

private lemma dist_mem_of_complex_norm_lem (u : AuxNs1909 k d) {t : ℂ} {η : ℝ} (hη : 0 < η)
    (ht : 1 + (∑ p, ‖u.1 p‖) / η < ‖t‖) : complexDef_508 u t ∈ ball (complexDef_5 k) η := by
  have h0 : 0 ≤ (∑ p, ‖u.1 p‖) / η := div_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _) hη.le
  rw [mem_ball, dist_eq_norm, complexDef_508, add_sub_cancel_left]
  refine norm_lt_of_complex_sum_lem u hη (by linarith) ?_
  have : (∑ p, ‖u.1 p‖) / η < ‖t‖ := by linarith
  rw [div_lt_iff₀ hη] at this
  linarith [mul_comm ‖t‖ η]

theorem aux_lem_6321 : auxDef_7818 := by
  intro hR k d hk
  obtain ⟨δ, η, r, hδ, hδ1, hη, hsep, hr, aux_sym_5102⟩ := complex_continuous_le_lem hR hk
  set ρ : AuxNs1909 k d → ℝ := fun u => 1 + (∑ p, ‖u.1 p‖) / η with hρ
  have hmem : ∀ x ∈ {x : AuxNs1909 k d × ℂ | ρ x.1 < ‖x.2‖}, complexDef_508 x.1 x.2 ∈ ball (complexDef_5 k) η :=
    fun x hx => dist_mem_of_complex_norm_lem x.1 hη hx
  have h_step_36804 : ∀ u, 1 ≤ ρ u := fun u => by
    have : 0 ≤ (∑ p, ‖u.1 p‖) / η := div_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _) hη.le
    simp only [hρ]; linarith
  have aux_sym_8036 : ∀ x ∈ {x : AuxNs1909 k d × ℂ | ρ x.1 < ‖x.2‖}, x.2 ≠ 0 := fun x hx h => by
    have := h_step_36804 x.1; simp only [mem_ofPred_eq, h, norm_zero] at hx; linarith
  refine ⟨ρ, fun x => x.2 ^ (k + 1) * r (complexDef_508 x.1 x.2), ?_, ?_, ?_⟩
  · simp only [hρ]; fun_prop
  · refine (continuous_snd.pow _).continuousOn.mul (hr.comp ?_ hmem)
    exact complex_continuous_ne_zero_lem_2.mono aux_sym_8036
  · intro u t ht
    have aux_sym_9449 : t ≠ 0 := aux_sym_8036 (u, t) ht
    have hnorm : ∀ t' : ℂ, t' ^ k = t ^ k → ρ u < ‖t'‖ := fun t' h' => by
      have : ‖t'‖ = ‖t‖ := by
        have := congrArg (‖·‖) h'
        simp only [norm_pow] at this
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').1 this
      rw [this]; exact ht
    have hW : ∀ t' : ℂ, t' ^ k = t ^ k →
        (aux_decl_332 (complexDef_508 u t')).IsRoot (r (complexDef_508 u t')) ∧ ‖r (complexDef_508 u t') - 1‖ < δ :=
      fun t' h' => aux_sym_5102 _ (hmem (u, t') (hnorm t' h'))
    obtain ⟨h_step_16576, aux_sym_8921⟩ := poly_eq_of_complex_lem_10 hk u (t ^ k)
    have hmaps : MapsTo (fun t' => (u, t').2 ^ (k + 1) * r (complexDef_508 (u, t').1 (u, t').2))
        {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) := by
      intro t' h'
      have h_step_42158 : t' ≠ 0 := aux_sym_8036 (u, t') (hnorm t' h')
      rw [mem_rootSet, coe_aeval_eq_eval]
      refine ⟨h_step_16576.ne_zero, ?_⟩
      simp only
      rw [← show t' ^ k = t ^ k from h', eval_eq_of_complex_lem_9 hk u h_step_42158, (hW t' h').1.eq_zero, mul_zero]
    have hinj : InjOn (fun t' => (u, t').2 ^ (k + 1) * r (complexDef_508 (u, t').1 (u, t').2))
        {t' | t' ^ k = t ^ k} := by
      intro t₁ h₁ t₂ h₂ h
      exact eq_of_complex_norm_lem_27 hδ hδ1 hsep (aux_sym_8036 (u, t₁) (hnorm t₁ h₁))
        (h₁.trans h₂.symm) (hW t₁ h₁).2 (hW t₂ h₂).2 h
    obtain ⟨h_step_47326, hbij⟩ := complex_eq_of_poly_lem_3 h_step_16576 aux_sym_8921 aux_sym_9449 hk hmaps hinj
    exact ⟨aux_sym_9449, h_step_47326, hbij⟩

end aux_sym_5167.aux_sym_7962.AuxNs5779
