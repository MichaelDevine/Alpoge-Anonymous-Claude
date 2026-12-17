module

public import Proofs.Measure.MeasureFilterNnreal9
public import Proofs.Measure.MeasureExpNnreal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs5754

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

private theorem aux_eq_lem_10912 (g : aux_sym_6503) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    i = j := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.fld_2681.le))
      g.fld_2271.le
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem indicator_le_lem_2 (g : aux_sym_6503) (n m i₀ kl aux_sym_2565 : ℕ) (hmn : m ≤ n) (hK : i₀ + aux_sym_2565 ≤ g.K) :
    AuxNs5949 n (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) ∧
      g.AuxNs4445 (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1)) ∧
      ∀ d μ, Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (auxDef_568 g i₀ kl aux_sym_2565).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.auxDef_5939]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (auxDef_568 g i₀ kl aux_sym_2565) := by
    unfold auxDef_568
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.aux_sym_2084 i →
      (ν ∈ auxDef_568 g i₀ kl aux_sym_2565 ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)) := by
    intro i ν hν
    simp only [auxDef_568, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, h_step_11192⟩
      obtain rfl := aux_eq_lem_10912 g hν h_step_11192
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.auxDef_5939]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.auxDef_5939]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.auxDef_5939]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.auxDef_5939]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.auxDef_5939]
    split_ifs
    · have hnot : μ ∉ auxDef_568 g i₀ kl aux_sym_2565 := by
        intro hb
        simp only [auxDef_568, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, h_step_14393⟩ := hb
        exact hμ j (by omega) h_step_14393
      simp [hnot]
    · rfl

private theorem filter_lem_30 {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    aux_sym_10207.Filter.AuxNs3837 K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_step_47676 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have h_step_12338 : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have aux_sym_5033 : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ h_step_47676 (by omega)
      have aux_sym_10106 : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [aux_sym_10106]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum h_step_12338)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have h_step_18645 : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM h_step_18645]
    have aux_sym_7098 : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (aux_sym_7098.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem aux_le_lem_9986 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem log_le_lem_170 (hH : expNnrealDef_4) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      aux_sym_4585 c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ aux_sym_2776 : ℝ, Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 aux_sym_2776 * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ AuxNs3837 ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.AuxNs3805 sc (Q' i) (Cone.auxDef_5939 m ((auxDef_568 g i₀ kl aux_sym_2565).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := nnreal_le_lem_23 hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 hS h_step_55190 hW hG hτ aux_sym_2776 h_step_15686
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have he0 := sc.aux_sym_1729
  have h_step_39840 : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ aux_sym_4786 he0).2 (by simpa [one_div] using sc.aux_sym_2272)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := aux_sym_9572.trans h_step_39840
  have h_step_8023 : aux_sym_4585 cF sc g sc.e⁻¹ := aux_sym_4585.aux_lem_21635 hW he1 hc
  obtain ⟨⟨-, h_step_37521⟩, h_step_54597⟩ := hE.aux_sym_7415
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_54597.2.2.1
  have h_step_37349 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le h_step_10953 he1
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_52251 : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_step_37349 hc).trans hG
  have h_step_15022 : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.aux_sym_7409]; norm_num)
  have h_step_40926 : sc.lo ≤ sc.Y := (sc.aux_sym_7862 P₀ hP₀).1.trans (sc.aux_sym_7862 P₀ hP₀).2
  have h_step_55406 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ h_step_37349 hc).trans hW.2.2.2.1
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_step_37349).trans h_step_55406).trans h_step_40926
  have h_step_33655 : (0 : ℝ) < sc.Y := by linarith
  have h_step_31605 : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ h_step_10953 (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) aux_sym_9572) _
    exact ((h1.trans h2).trans h_step_54597.2.2.2.1).trans h_step_40926
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have h_step_73 : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_8394 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hΘ := hS.aux_sym_1209
  have h_step_6458 : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← h_step_73, ← pow_mul, mul_comm]; exact hS.fld_748
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have h_step_32386 : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans h_step_6458
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have h_step_74 : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have h_step_40367 : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have h_step_53620 : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.fld_1062
    linarith [hS.r_le]
  have h_step_8188 : Real.log sc.Y ≤ u := hS.log_fld_49.trans h_step_32386
  have h_step_18580 : Real.log g.β ≤ u := (Real.log_le_log (by linarith) h_step_31605).trans h_step_8188
  have h_step_8625 : Real.log sc.T ≤ 4000 * u := by
    rw [h_step_73, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ h_step_17974
  have h_step_51460 : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 aux_sym_2776 := le_max_left _ _
  have h_step_33487 : Real.log (max 1 aux_sym_2776) ≤ u ^ 2 := by
    have h_step_8675 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) h_step_32386 2
    rcases le_or_gt aux_sym_2776 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨aux_sym_4995, aux_sym_6735⟩ : ∃ aux_sym_4995 : ℝ, aux_sym_4995 = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have h_step_44683 : 1 ≤ aux_sym_4995 := by
    rw [aux_sym_6735]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_40752) (one_le_pow₀ h_step_37349)
  have h_step_38094 : Real.log aux_sym_4995 ≤ u ^ 4 / 4 + u := by
    rw [aux_sym_6735, Real.log_mul (pow_pos h_step_33655 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (h_step_55406.trans h_step_40926)
    have h2 := h_step_55190
    rw [h_step_51316] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 aux_sym_2776 * K) * aux_sym_4995 := ⟨_, rfl⟩
  have aux_sym_4735 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 aux_sym_2776 * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, h_step_50357, h_step_50136⟩ := aux_le_lem_9986 aux_sym_4735 hRK h_step_44683
  rw [← hX] at hXE h_step_50357 h_step_50136
  have hX1 : 1 ≤ X := aux_sym_4735.trans hXE
  have h_step_19400 : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have h_step_4308 : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have h_step_38635 : 0 < max 1 aux_sym_2776 * K := by linarith
    rw [hX, Real.log_mul (mul_pos h_step_4308 h_step_38635).ne' (by linarith : (0 : ℝ) < aux_sym_4995).ne',
      Real.log_mul h_step_4308.ne' h_step_38635.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 aux_sym_2776).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have aux_sym_4104 : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h_step_4013 : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have h_step_30509 : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have h_step_17673 : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [h_step_30509, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have h_step_12118 : (1 : ℝ) ≤ M := by rw [h_step_30509]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast h_step_12118
  have h_step_660 : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have h_step_14570 : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have aux_sym_7333 : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log aux_sym_7333 (by rw [h_step_30509]; exact mul_le_mul_of_nonneg_right h_step_4013 (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have h_step_6634 : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h_step_47213 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 aux_sym_4104
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have h_step_56024 : 0 ≤ Real.log M := Real.log_nonneg h_step_12118
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi h_step_14570 h_step_56024 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have aux_sym_5555 : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have aux_sym_3657 : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have aux_sym_9236 : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left aux_sym_3657 (sq_nonneg u)
    have aux_sym_4183 : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have h_step_44025 : u ^ 4 / 2 ≤ sc.T := by
    rw [← h_step_51316]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have h_step_18664 : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have h_step_43752 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (h_step_18664 i)]
    exact Real.exp_le_exp.mpr ((h_step_6634 i).trans h_step_44025)
  have h_step_50631 : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_12118)
  have aux_sym_903 : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← aux_sym_6735]
    exact (h_step_50136.trans hXB).trans (h_step_50631 i)
  obtain ⟨hst, hon, hle⟩ := indicator_le_lem_2 g sc.n m i₀ kl aux_sym_2565 (hS.fld_1062.trans hS.r_le_n) hS.fld_750
  have h_step_25364 : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.exp_fld_16]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h_step_54597.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.fld_750; omega)
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ h_step_17974 (by omega)) hE.aux_sym_7269
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), h_step_25364, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (h_step_50357.trans hXB).trans (h_step_50631 i)
  · rw [h_step_8394, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (h_step_50631 i))
  · rw [h_step_51316]
    exact h_step_6634 i
  · exact filter_lem_30 (by linarith) B M hM1 h_step_17673
  · exact ⟨fun i => by
      haveI := h_step_25364 i
      exact (hF w sc g sc.e⁻¹ h_step_39840 (by rw [inv_inv]) h_step_8023 h_step_52251 h_step_15022 h_step_37521 _ _ hst hon hle (aux_sym_903 i) (h_step_43752 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have h_step_298 : 100 ≤ sc.G := by linarith [sc.aux_sym_10381, sc.aux_sym_5686]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end aux_sym_10207.Filter.AuxNs5754
