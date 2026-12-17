module
public import Proofs.Measure.MeasurableMeasureIntegralLe34
public import Proofs.Measure.MeasureZmodPrime102

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs124.MeasureIntegrableNs6
open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_29 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = b m μ) (E : aux_sym_1797 → ZMod (p ^ n)) :
    zmodPrimeNnrealDef_6 S n a E = zmodPrimeNnrealDef_6 S n b E := by
  unfold zmodPrimeNnrealDef_6
  congr 1
  funext m
  congr 1
  funext μ
  simp only [aux_sym_9833.aux_sym_23, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
theorem eq_of_zmod_nnreal_lem_3 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n a c E₁ E₂ v = zmodNnrealDef_14 S n b e E₁ E₂ v := by
  have h1 : zmodPrimeNnrealDef_6 S n a = zmodPrimeNnrealDef_6 S n b := funext (eq_of_zmod_nnreal_lem_29 S hab)
  have h2 : zmodPrimeNnrealDef_6 S n c = zmodPrimeNnrealDef_6 S n e := funext (eq_of_zmod_nnreal_lem_29 S hce)
  simp only [zmodNnrealDef_14, h1, h2]

theorem integral_of_measure_integrable_lem {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (h_step_41257 : Integrable (fun μ => A μ * A μ) m) (h_step_27643 : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (h_step_23329 : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have aux_sym_7635 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (h_step_41257.add h_step_27643).const_mul _
  have aux_sym_4725 : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have aux_sym_8488 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := aux_sym_7635.sub aux_sym_4725
  have aux_sym_5959 : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := h_step_23329.const_mul _
  rw [integral_add aux_sym_8488 aux_sym_5959, integral_sub aux_sym_7635 aux_sym_4725] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add h_step_41257 h_step_27643] at e
  linear_combination e

omit [W.IsDense] in
theorem of_nnreal_lem_458 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem card_of_zmod_nnreal_lem_2 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * primeNnrealDef_5 p n a c - 2 * N.card * integralPrimeNnrealDef_4 p n a c +
        2 * (N.card : ℝ) ^ 2 * aux_decl_156 p n (aux_sym_6004 N.card a c) (aux_sym_6004 N.card a c) := by
  have aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) (fun _ : aux_sym_1797 => ()) := AuxNs325.aux_lem_29309 hE.1
  have hy : ∀ v ∈ N, aux_sym_34 (fun _ : aux_sym_1797 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [aux_sym_10020.nnreal_eq_zero_lem_2] using h
  have hs := nnreal_card_of_zmod_lem S hW ha hc hac hk hd hE aux_sym_5944 hy s
  simp only [aux_sym_10020.aux_sym_4274, AuxNs5099.aux_eq_zero_lem_2115] at hs
  rw [hs, aux_sym_10020.aux_eq_lem_14871, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_step_4589
  set t := aux_sym_6004 N.card a c with h_step_40009
  have aux_sym_6142 : k ≠ 0 := by
    rw [h_step_4589]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := card_eq_zero_of_nnreal_lem (N := N) hW ha hc hac hk hd
  have hA := aux_lem_30060 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := aux_lem_5679 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • zmodNnrealFinsetDef_12 N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : AuxNs5949 n b₁ := of_nnreal_lem_458 hA _
  have hB₂ : AuxNs5949 n b₂ := of_nnreal_lem_458 hC _
  have e₁ : ∀ i, ∀ μ ∈ aux_decl_165 p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ aux_decl_165 p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have aux_sym_3898 : ∀ i, ∀ μ ∈ aux_decl_165 p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (AuxNs6175.aux_lt_lem_1033 hW hμ)
    simp only [h_step_40009, aux_sym_6004]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ aux_decl_165 p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := aux_sym_3898 i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ aux_decl_165 p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have hX : zmodNnrealDef_14 S n (a - t) (c + t) E₁ E₂ s = zmodNnrealDef_14 S n b₁ b₂ E₁ E₂ s :=
    eq_of_zmod_nnreal_lem_3 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, AuxStruct209.eq_of_zmod_lem_171 S hB₁ hB₂ hE s]
  have aux_sym_969 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_step_4589]
  rw [aux_sym_969]
  simp only [primeNnrealDef_5, integralPrimeNnrealDef_4, aux_decl_156, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (aux_sym_9833.aux_sym_23 p (b₁ i) μ : ℝ) = aux_sym_9833.aux_sym_23 p (a i) μ - aux_sym_9833.aux_sym_23 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (aux_sym_9833.aux_sym_23 p (b₂ i) μ : ℝ) = aux_sym_9833.aux_sym_23 p (c i) μ + aux_sym_9833.aux_sym_23 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (aux_decl_165 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * aux_sym_9833.aux_sym_23 p (t i) μ * (aux_sym_9833.aux_sym_23 p (a i) μ - aux_sym_9833.aux_sym_23 p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ aux_decl_165 p
    · have hμ0 : 0 < μ := lt_trans one_pos (AuxNs6175.aux_lt_lem_1033 hW hμ)
      simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, h_step_40009, aux_sym_6004]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have pa := (aux_lem_1847 (p := p) ha i).1
  have pc := (aux_lem_1847 (p := p) hc i).1
  have pb₁ := (aux_lem_1847 (p := p) hB₁ i).1
  have pb₂ := (aux_lem_1847 (p := p) hB₂ i).1
  have h_step_32160 := aux_lem_509 pa pa
  have h_step_32466 := aux_lem_509 pc pc
  have h_step_49340 := aux_lem_509 pb₁ pb₁
  have h_step_43232 := aux_lem_509 pb₂ pb₂
  have h_step_43612 := aux_lem_509 pa pb₁
  have h_step_50792 := aux_lem_509 pa pc
  have h_step_11821 := aux_lem_509 pb₁ pa
  have h_step_22531 := aux_lem_509 pb₁ pc
  have h_step_44831 : Integrable (fun μ => (aux_sym_9833.aux_sym_23 p (t i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (t i) μ) (measureEnnrealDef p) := by
    refine ((h_step_32160.sub (h_step_43612.const_mul 2)).add h_step_49340).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have h_step_43354 : Integrable (fun μ => (aux_decl_165 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (measureEnnrealDef p) := by
    refine ((((h_step_32160.sub h_step_50792).sub h_step_11821).add h_step_22531).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have aux_sym_2202 : ∀ μ, (N.card : ℝ) ^ 2 * ((aux_sym_9833.aux_sym_23 p (b₁ i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (b₁ i) μ +
      (aux_sym_9833.aux_sym_23 p (b₂ i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((aux_sym_9833.aux_sym_23 p (a i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (a i) μ + (aux_sym_9833.aux_sym_23 p (c i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (c i) μ) -
        2 * N.card * (aux_decl_165 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((aux_sym_9833.aux_sym_23 p (t i) μ : ℝ) * aux_sym_9833.aux_sym_23 p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integral_of_measure_integrable_lem (m := measureEnnrealDef p) (N.card : ℝ) h_step_32160 h_step_32466 h_step_49340 h_step_43232 h_step_44831 h_step_43354 aux_sym_2202
  rw [← integral_indicator measurable_lem_43]
  simp only [integralPrimeNnrealDef]
  linear_combination key

end aux_sym_10207.AuxNs124.MeasureIntegrableNs6
