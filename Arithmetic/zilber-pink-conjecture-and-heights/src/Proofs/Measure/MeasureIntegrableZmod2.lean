module
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureIntegral108
public import Proofs.Measure.MeasurableMeasureIntegral123
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Topology.TendstoNhdsFilter34
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasurableMeasureIntegralLe53

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

private theorem of_nnreal_lem_271 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem eq_of_zmod_nnreal_lem_5 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = b m μ) (E : aux_sym_1797 → ZMod (p ^ n)) :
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
private theorem eq_of_zmod_nnreal_lem_50 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    zmodNnrealDef_14 S n a c E₁ E₂ v = zmodNnrealDef_14 S n b e E₁ E₂ v := by
  have h1 : zmodPrimeNnrealDef_6 S n a = zmodPrimeNnrealDef_6 S n b := funext (eq_of_zmod_nnreal_lem_5 S hab)
  have h2 : zmodPrimeNnrealDef_6 S n c = zmodPrimeNnrealDef_6 S n e := funext (eq_of_zmod_nnreal_lem_5 S hce)
  simp only [zmodNnrealDef_14, h1, h2]

private theorem eq_of_zmod_nnreal_lem_33 {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : zmodNnrealDef_14 S n (t • a) (t • c) E₁ E₂ v = t • zmodNnrealDef_14 S n a c E₁ E₂ v := by
  have hl := (aux_lem_14401 (p := p) hE v).1
  simp only [zmodNnrealDef_14, aux_sym_5829]
  rw [aux_lem_17964 S ha t hl.aux_decl_90, aux_lem_17964 S hc t hl.snd, aux_sym_10020.aux_sym_7451]

theorem nnreal_card_of_zmod_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => zmodNnrealDef_14 S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • zmodNnrealDef_14 S n (a - aux_sym_6004 N.card a c) (c + aux_sym_6004 N.card a c) E₁ E₂ s ⊞₂ aux_sym_312 p N y s := by
  have hw := dist_le_of_zmod_nnreal_lem_20 S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE aux_sym_5944 hy s
  obtain ⟨h0, hAC⟩ := card_eq_zero_of_nnreal_lem (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_step_4589
  have aux_sym_6142 : k ≠ 0 := by
    rw [h_step_4589]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := aux_lem_30060 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := aux_lem_5679 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : zmodNnrealFinsetDef_12 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • zmodNnrealFinsetDef_12 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ aux_sym_6142, one_smul]
  have aux_sym_2158 : zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) = k • (k⁻¹ • zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ aux_sym_6142, one_smul]
  rw [eA, aux_sym_2158, eq_of_zmod_nnreal_lem_33 S (of_nnreal_lem_271 hA _) (of_nnreal_lem_271 hC _) hE]
  congr 1
  refine eq_of_zmod_nnreal_lem_50 S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ aux_sym_6142, one_mul]

omit [W.IsDense] in
private theorem of_nnreal_lem_275 {a b c e t : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) (hc : AuxNs5949 n c)
    (he : AuxNs5949 n e)
    (h : ∀ i, ∀ μ ∈ aux_decl_165 p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    aux_decl_156 p n b b + aux_decl_156 p n e e + (aux_decl_156 p n a a + aux_decl_156 p n c c) - 2 * (aux_decl_156 p n b a + aux_decl_156 p n e c) =
      2 * aux_decl_156 p n t t := by
  simp only [aux_decl_156, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_step_49573 := aux_lem_509 (aux_lem_1847 (p := p) hb i).1 (aux_lem_1847 (p := p) hb i).1
  have h_step_48094 := aux_lem_509 (aux_lem_1847 (p := p) he i).1 (aux_lem_1847 (p := p) he i).1
  have h_step_32160 := aux_lem_509 (aux_lem_1847 (p := p) ha i).1 (aux_lem_1847 (p := p) ha i).1
  have h_step_32466 := aux_lem_509 (aux_lem_1847 (p := p) hc i).1 (aux_lem_1847 (p := p) hc i).1
  have h_step_11821 := aux_lem_509 (aux_lem_1847 (p := p) hb i).1 (aux_lem_1847 (p := p) ha i).1
  have h_step_7431 := aux_lem_509 (aux_lem_1847 (p := p) he i).1 (aux_lem_1847 (p := p) hc i).1
  simp only [integralPrimeNnrealDef]
  have aux_sym_8671 : Integrable (fun μ => (aux_sym_23 p (b i) μ : ℝ) * aux_sym_23 p (b i) μ + (aux_sym_23 p (e i) μ : ℝ) * aux_sym_23 p (e i) μ)
      (measureEnnrealDef p) := h_step_49573.add h_step_48094
  have aux_sym_10340 : Integrable (fun μ => (aux_sym_23 p (a i) μ : ℝ) * aux_sym_23 p (a i) μ + (aux_sym_23 p (c i) μ : ℝ) * aux_sym_23 p (c i) μ)
      (measureEnnrealDef p) := h_step_32160.add h_step_32466
  have aux_sym_7506 : Integrable (fun μ => (aux_sym_23 p (b i) μ : ℝ) * aux_sym_23 p (a i) μ + (aux_sym_23 p (e i) μ : ℝ) * aux_sym_23 p (c i) μ)
      (measureEnnrealDef p) := h_step_11821.add h_step_7431
  have h_step_53675 : Integrable (fun μ => ((aux_sym_23 p (b i) μ : ℝ) * aux_sym_23 p (b i) μ + (aux_sym_23 p (e i) μ : ℝ) * aux_sym_23 p (e i) μ) +
      ((aux_sym_23 p (a i) μ : ℝ) * aux_sym_23 p (a i) μ + (aux_sym_23 p (c i) μ : ℝ) * aux_sym_23 p (c i) μ)) (measureEnnrealDef p) := aux_sym_8671.add aux_sym_10340
  have h_step_26803 : Integrable (fun μ => 2 * ((aux_sym_23 p (b i) μ : ℝ) * aux_sym_23 p (a i) μ + (aux_sym_23 p (e i) μ : ℝ) * aux_sym_23 p (c i) μ))
      (measureEnnrealDef p) := aux_sym_7506.const_mul 2
  rw [← integral_add h_step_49573 h_step_48094, ← integral_add h_step_32160 h_step_32466, ← integral_add aux_sym_8671 aux_sym_10340, ← integral_add h_step_11821 h_step_7431,
    ← integral_const_mul, ← integral_sub h_step_53675 h_step_26803, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

theorem card_le_lem_205 (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    (hac : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ aux_decl_165 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • zmodNnrealDef_14 S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * aux_decl_156 p n (aux_sym_6004 N.card a c) (aux_sym_6004 N.card a c) := by
  have aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) (fun _ : aux_sym_1797 => ()) := AuxNs325.aux_lem_29309 hE.1
  have hy : ∀ v ∈ N, aux_sym_34 (fun _ : aux_sym_1797 => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [aux_sym_10020.nnreal_eq_zero_lem_2] using h
  have hs := nnreal_card_of_zmod_lem S hW ha hc hac hk hd hE aux_sym_5944 hy s
  simp only [aux_sym_10020.aux_sym_4274, AuxNs5099.aux_eq_zero_lem_2115] at hs
  rw [hs, aux_sym_10020.dist_eq_of_nnreal_lem, mul_pow]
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
  have hB₁ : AuxNs5949 n b₁ := of_nnreal_lem_271 hA _
  have hB₂ : AuxNs5949 n b₂ := of_nnreal_lem_271 hC _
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
  have h21 : ∀ i, ∀ μ ∈ aux_decl_165 p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [aux_sym_3898 i μ hμ]
  have hca : ∀ i, ∀ μ ∈ aux_decl_165 p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : zmodNnrealDef_14 S n (a - t) (c + t) E₁ E₂ s = zmodNnrealDef_14 S n b₁ b₂ E₁ E₂ s :=
    eq_of_zmod_nnreal_lem_50 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, dist_lem, ← aux_sym_2604, ← aux_sym_2604, eq_of_zmod_lem_341 S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    eq_of_zmod_lem_341 S ha ha hc hc hca hca hE, eq_of_zmod_lem_341 S hB₁ ha hB₂ hc h21 hca hE]
  have key := of_nnreal_lem_275 (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have aux_sym_969 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_step_4589]
  rw [aux_sym_969]
  ring_nf
  exact le_rfl

end aux_sym_9833.Cone
