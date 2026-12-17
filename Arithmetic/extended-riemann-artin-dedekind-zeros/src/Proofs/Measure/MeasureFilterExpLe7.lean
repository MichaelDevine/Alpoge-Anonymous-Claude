module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Measure.MeasureFilterExpNeZero3
public import Proofs.Measure.MeasureFilterExpNeZero
public import Proofs.Measure.MeasureExpNnreal
public import Proofs.Measure.MeasureZmodPrime58
public import Proofs.Measure.MeasurableMeasureIntegrableLe47
public import Proofs.Measure.MeasurableMeasureFilter12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureFilterNs15
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

private theorem aux_le_lem_5253 {sc : AuxStruct286} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (h_step_41210 : Θ ^ c ≤ sc.T) : aux_sym_7357.aux_decl_302 sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_23845 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans h_step_41210
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul h_step_23845.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold aux_sym_7357.aux_decl_302
  rw [Real.rpow_neg aux_sym_4786.le, Real.rpow_neg h_step_23845.le]
  exact inv_anti₀ (by positivity) h2

private theorem aux_le_lem_9651 {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (aux_sym_6035 : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have h_step_23845 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg h_step_23845.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul h_step_23845.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg h_step_23845.le, ← Real.rpow_add h_step_23845]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with h_step_37092
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_step_23845 _
  have aux_sym_5513 : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have h_step_8675 : 10000 ≤ Θ ^ 2 := by nlinarith
    have h_step_26633 : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right h_step_26633 (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem exp_log_ne_zero_lem_7 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.AuxNs6603 (Θ ^ (-(A : ℝ))) fun P =>
        distDef_23 (Θ ^ (-(A : ℝ))) (zmodDef_54 (w := w) sc.n (aux_sym_305.aux_decl_837 r k (aux_sym_305.aux_sym_3755 r (r - k) k (finsetSumDef_115 g f))) P)
          (fun E => aux_sym_10693 sc.n ϖ (r - k) k g f P (zmodDef_229 k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := exp_log_ne_zero_lem_14 hTS h_step_8873
  obtain ⟨c₂, h₂⟩ := exp_log_ne_zero_lem_9
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_step_8765 h_step_40367 h_step_41210 h_step_55190 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_45884).trans hG
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have aux_sym_514 : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_54585 : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ h_step_45884 h).trans hG
  have h_step_23467 : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ aux_sym_4939 h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_step_36657 h).trans h_step_41210
  have aux_sym_6506 : ∀ c', c' ≤ max c₁ c₂ → AuxNs1240 c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 h)), hR.1.2⟩, aux_sym_4585.aux_lem_21635 hR.2 aux_sym_9572 h⟩
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) h_step_41210
  obtain ⟨h_step_4250, h_step_47700, hP⟩ := AuxNs6290.log_ne_zero_of_exp_nnreal_lem w.aux_sym_545 aux_sym_514 hW h_step_8765 aux_sym_7601 h_step_55190 hK hϖ hf ht
  generalize hm : r - k = m
  have aux_sym_1068 : m + k = r := by omega
  obtain ⟨δ, kl, aux_sym_6035, h_step_39441, h_step_49001⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.AuxNs6603 δ fun P => distDef_23 δ (aux_sym_10693 sc.n ϖ m k g f P)
        (zmodDef_80 (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨aux_sym_7357.aux_decl_302 sc 6, 0, Real.rpow_nonneg aux_sym_4786.le _, aux_le_lem_5253 A h_step_36657 h_step_54585 h_step_41210,
        h₂ w sc g (aux_sym_6506 c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (h_step_23467 c₂ hc₂) Θ _ h1 hrn h_step_8765 h_step_40367 (mΘ c₂ hc₂) h_step_55190 hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (aux_sym_6506 c₁ (le_max_left _ _)) (aux_sym_4585.aux_lem_21635 hW aux_sym_9572 hc₃) (mG c₃ hc₃) hT (h_step_23467 c₃ hc₃) he Θ r m k hpos
          aux_sym_1068 hrn h_step_8765 h_step_40367 (mΘ c₃ hc₃) h_step_55190 hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have h_step_33155 : ∀ P ∈ sc.ω.S, primeSumDef (P : ℕ) sc.n (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) (aux_sym_305.aux_sym_3755 r m k (finsetSumDef_115 g f)) ≤
      72 * Θ ^ 4 := by
    intro P h_step_32314
    obtain ⟨-, hB, -⟩ := hP P h_step_32314
    refine (AuxNs6290.le_of_prime_nnreal_lem_2 hB aux_sym_1068).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) h_step_4250 aux_sym_1930 (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold AuxNs26.AuxNs6603 at h_step_49001 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (h_step_49001.trans (h_step_39441.trans (Real.rpow_le_rpow_of_exponent_le h_step_36657 (by push_cast; linarith))))
  intro P h_step_1237
  simp only [Finset.mem_filter] at h_step_1237 ⊢
  refine ⟨h_step_1237.1, fun hQ => h_step_1237.2 ?_⟩
  obtain ⟨h_step_29253, hB, h_step_30432⟩ := hP P h_step_1237.1
  have hA := AuxNs6290.of_prime_nnreal_lem_2 (w := w) aux_sym_1068 hrn (sc.ω.aux_sym_9979 P h_step_1237.1) h_step_29253 sc.aux_sym_1418 h_step_47700 hB h_step_30432 aux_sym_6035 hQ
  exact fun E E' hu => (hA E E' hu).trans (aux_le_lem_9651 A h_step_40367 (h_step_33155 P h_step_1237.1) aux_sym_6035 h_step_39441)

end aux_sym_10207.aux_sym_142.MeasureFilterNs15
