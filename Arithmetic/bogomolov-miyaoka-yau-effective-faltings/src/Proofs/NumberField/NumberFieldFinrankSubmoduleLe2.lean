import Proofs.NumberField.NumberFieldPlaceTraceLe5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388.AuxNs2989

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_5758 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem aux_eq_zero_lem_103 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [aux_sym_2211, h]

private theorem aux_eq_zero_lem_1206 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [aux_sym_2211, h]

private theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  rw [aux_sym_2211, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem log_le_lem_300 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    aux_sym_2211 a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem finset_option_eq_lem_2 {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem log_le_lem_329 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem aux_lem_13107 : auxDef_12688 := by
  intro hR h_step_10328 h_step_21675 reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, h_step_17996, aux_sym_6035, h_step_44936⟩ := exp_ne_zero_lem (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with h_step_54219
  have h_step_36501 : Δ ≠ 0 := pow_ne_zero _ aux_sym_6035
  have h_step_19360 : ∀ t : 𝓞 F, auxDef_11231 n (Δ * t) := fun t => h_step_10328 F n δ t h_step_17996
  obtain ⟨k, β, aux_sym_5302, h_step_54176, h_step_51269, h_step_54648⟩ := finrank_exp_le_lem_6 hR reduced n h_step_36501 h_step_19360
  set d := finrank ℚ F with h_step_12493
  set l := numberFieldFinrankLogDef_102 F with hl
  have h_step_17229 : 0 ≤ l := aux_le_lem_5758
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with h_step_23840
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ aux_sym_1538
  have h_step_6656 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp h_step_17229
  have h_step_26053 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) h_step_6656
  have aux_sym_4939 : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * finrankExpDef F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ aux_sym_1538 (by omega)
    calc 16 * (d : ℝ) * finrankExpDef F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [finrankExpDef]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨aux_sym_3597, hbf, h_step_46864⟩ := h_step_21675 F Δ G h_step_36501 hframe
  have h_step_30152 : ∀ i, auxDef_11231 n (aux_sym_3597 i) := fun i => by
    obtain ⟨t, ht⟩ := h_step_46864 i
    rw [ht]
    exact h_step_19360 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := finset_option_eq_lem_2 (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := aux_sym_5302
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim aux_sym_3597 β) with hm
  have h_step_53394 : auxDef_11231 n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have h_step_21186 : auxDef_11231 n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have h_step_24664 : ∀ o, auxDef_11231 n (m o) := by
    rintro (_ | i | j)
    · exact h_step_53394
    · exact h_step_30152 i
    · exact h_step_54176 j
  have h_step_18164 : ∀ o, aux_sym_2211 (m o) ≤ x := by
    rintro (_ | i | j)
    · exact aux_eq_zero_lem_103.trans_le hx0
    · exact log_le_lem_300 (by linarith) (hbf.1 i)
    · refine log_le_lem_300 (by linarith) ((h_step_51269 j).trans ?_)
      have h_step_54400 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast aux_sym_5302) _).trans
          (pow_le_pow_right₀ aux_sym_1538 (by have := Nat.clog_mono_right 2 aux_sym_5302; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul h_step_54400 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have h_step_6626 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_1538) (Real.one_le_exp (by linarith))
      linarith
    have h_step_49986 : house (δ : F) ≤ B := h_step_44936.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have h_step_14540 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [h_step_54219]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) h_step_49986 _)
    have h_step_14151 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) h_step_14540
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) h_step_14151
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, log_le_lem_329 d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_step_24664 o
    · rw [Function.extend_apply' _ _ _ h]
      exact h_step_21186
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_step_18164 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, aux_eq_zero_lem_1206]
      exact hx0
  · have := aux_lem_23 (d := d) hd hn h_step_17229 h_step_6656 h_step_6626
    simpa [numberFieldFinrankLogDef_47] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + aux_sym_5225 F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, h_step_1963⟩ := finrank_sum_le_lem_4 aux_sym_4939 hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * aux_sym_3597 i with h_step_6567
    have h_step_32084 : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (aux_sym_3597 i : F) := by
      rw [h_step_6567]
      push_cast
      rfl
    have h_step_21440 : auxDef_11231 n rem := by
      have hyL : y ∈ submoduleDef_16 hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * aux_sym_3597 i ∈ submoduleDef_16 hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show aux_sym_3597 i ∈ submoduleDef_16 hR n from h_step_30152 i)
      exact (submoduleDef_16 hR n).sub_mem hyL hs
    have h_step_5168 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := h_step_32084 ▸ h_step_1963
    obtain ⟨c', hc', h_step_14911⟩ := h_step_54648 rem h_step_21440
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * aux_sym_3597 i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', h_step_6567]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (exp_log_le_lem_127 hd aux_sym_4939 hxz
            ((exp_le_lem_274 y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (h_step_14911 j).trans (exp_log_le_lem_103 hd aux_sym_5302 aux_sym_4939 hxz (house_nonneg _) h_step_5168)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
