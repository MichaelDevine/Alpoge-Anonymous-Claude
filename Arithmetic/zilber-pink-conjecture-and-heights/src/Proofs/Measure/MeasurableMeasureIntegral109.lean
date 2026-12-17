module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureIntegralLe58
public import Proofs.Measure.MeasureGaloisNumberField348
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldLe373
public import Proofs.Measure.MeasureGaloisNumberFieldLe390
public import Proofs.Measure.MeasureIntegralExpLt
public import Proofs.Measure.MeasurableMeasureLog6
public import Proofs.Measure.MeasurableMeasureGaloisLe11
public import Proofs.Measure.MeasurableMeasureContinuous2
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodPrime172
public import Proofs.Measure.MeasureIntegrableIntegralLe90
public import Proofs.Measure.MeasureExpLogLe14
public import Proofs.Measure.MeasureIntegralGalois18
public import Proofs.Measure.MeasureGaloisNumberFieldEq146

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

private theorem of_measurable_nnreal_lem_16 {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    AuxNs5949 1 (aux_sym_8013 γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold aux_sym_8013
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold aux_sym_8013
    split_ifs
    · exact hB μ
    · simp
  · unfold aux_sym_8013
    split_ifs <;> simp_all
  · unfold aux_sym_8013
    simp [show m ≠ 0 by omega]

private theorem of_measurable_log_lem_3 (ω : AuxNs26) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S) :
    AuxNs2219 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 γ) := by
  refine ⟨fun P _ => ⟨fun _ => of_measurable_nnreal_lem_16 hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using aux_sym_5417 P hP⟩
  dsimp only [aux_sym_8013]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem sum_mem_of_nnreal_finset_lem_9 (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_8013]
  split_ifs <;> simp

private theorem integral_le_lem_28 {e : ℝ → ℝ} {η : ℝ} (he : AuxNs1583 η e) (hη : 0 < η)
    (aux_sym_600 : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.fld_1267 x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem aux_le_lem_8441 {e : ℝ → ℝ} {η h β : ℝ} (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ logDef_107 e η h β j₁ j₂ μ := by
  unfold logDef_107
  split_ifs
  · exact (aux_mem_lem_1682 he hη aux_sym_600 hh hh' _ _ _).1
  · exact le_rfl

private theorem aux_le_lem_8970 {e : ℝ → ℝ} {η h β : ℝ} (he : AuxNs1583 η e) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : logDef_107 e η h β j₁ j₂ μ ≤ 1 := by
  unfold logDef_107
  split_ifs
  · exact (aux_mem_lem_1682 he hη aux_sym_600 hh hh' _ _ _).2
  · norm_num

private theorem measurable_lem_115 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logDef_107 e η h β j₁ j₂) := by
  unfold logDef_107
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => finsetSumDef_141 e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem aux_le_lem_2096 (c₁ : ℕ) {lq z Φ aux_sym_8729 aux_sym_5471 A h η L S : ℝ} (hL : 100 ≤ L) (h_step_37854 : 0 < A)
    (hqz : lq ≤ z) (h_step_18726 : 0 ≤ z) (hX1 : 0 ≤ aux_sym_8729) (h1 : aux_sym_8729 ≤ Φ + 500 * A * h / η ^ 2) (h2 : aux_sym_5471 ≤ 100 * A / η)
    (h_step_44797 : 1 / η ≤ L) (h_step_52864 : S ^ 30 ≤ A) :
    lq * aux_sym_8729 + L ^ c₁ * aux_sym_5471 + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have h_step_14704 : 0 < L := by linarith
  have aux_sym_6716 := mul_le_mul hqz h1 hX1 h_step_18726
  have aux_sym_7381 := mul_le_mul_of_nonneg_left h2 (pow_nonneg h_step_14704.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_step_44797 (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg h_step_14704.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg h_step_14704.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have aux_sym_7858 : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have h_step_36067 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left h_step_36067 (pow_nonneg h_step_14704.le _) |>.trans_eq' (by ring)
  have aux_sym_755 : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_47801 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left h_step_47801 h_step_37854.le
  have aux_sym_5406 : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have h_step_4677 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have h_step_37835 : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [aux_sym_6716, aux_sym_7381, step4, aux_sym_5406, h_step_4677, step5, h_step_52864, h_step_37835]

private theorem aux_le_lem_1968 (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have h_step_14704 : 0 < L := by linarith
  have aux_sym_9303 : 1 ≤ L := by linarith
  have h_step_24385 : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg h_step_14704.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ aux_sym_9303) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 h_step_24385
    linarith
  have h_step_36067 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ aux_sym_9303 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have h_step_37569 : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left h_step_37569 (pow_nonneg h_step_14704.le c₁)
    linarith
  have h_step_34622 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ aux_sym_9303 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have aux_sym_2616 : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left h_step_36067 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have aux_sym_9157 : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right h_step_34622 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem integral_exp_le_lem_9 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : logDef_142 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 100 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → Real.log G ≤ aux_sym_899 → aux_sym_899 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ aux_sym_899 → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ 4 ≤ G →
    ω.AuxNs381 ((l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ c) (Real.exp aux_sym_899) → w.AuxNs1736 ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * aux_sym_899 →
    w.AuxNs2627 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (logDef_107 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, logDef_107 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * (500 * z * h / η ^ 2 + aux_sym_899 ^ c))
      (aux_sym_899 ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := AuxNs5138.integral_exp_le_lem_13 L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G aux_sym_899 η h l z Y b q aux_sym_989 aux_sym_2439 j₁ j₂ hreg aux_sym_10160 hL h_step_34078 h_step_40934 hLc hη aux_sym_600 h_step_14866 hh hh' hj hK h_step_21294 h_step_16026 hY hG hW hT hb
    hlb h_step_34073 hbq hqz hz
  have he : AuxNs1583 η (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) := aux_lem_4548 hη aux_sym_600 (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have aux_sym_9303 : 1 ≤ aux_sym_899 := by linarith
  have h_step_14704 : 0 < aux_sym_899 := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_step_49658 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_1386
  have h_step_18726 : 0 ≤ z := h_step_49658.trans hqz
  have h_step_37854 : 0 < (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := mul_pos h_step_21294 (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have h_step_40933 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have h_step_46499 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans h_step_40933
  have aux_sym_2784 : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have h_step_8232 : aux_sym_899 ≤ S := ((le_self_pow₀ aux_sym_9303 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans aux_sym_2784
  have h_step_13312 : aux_sym_899 ^ c₁ ≤ S := ((pow_le_pow_right₀ aux_sym_9303 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans aux_sym_2784
  have h_step_35427 : Real.log q ≤ S := (AuxNs1686.AuxNs2627.aux_sym_345 w h_step_34073 ()).1
  have h_step_660 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp aux_sym_899).le).trans h_step_8232
  have h_step_49188 : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := h_step_16026.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (auxDef_1837 η h) : (0 : ℝ) ≤ auxDef_1837 η h)]) hh.le)) h_step_21294.le)
  have aux_sym_4153 : 1 ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := (one_le_pow₀ hS1).trans h_step_49188
  have h_step_52864 : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans h_step_49188
  have h_step_28294 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans h_step_49188)
  have haG : (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ aux_sym_4153 (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have h_step_48525 : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨h_step_16026.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right h_step_48525 hh.le)) h_step_21294.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (auxDef_1837 η h) : (0 : ℝ) ≤ auxDef_1837 η h)]) hh.le)) h_step_21294.le⟩
  have h_step_52683 := aux_le_lem_8519 he hη aux_sym_600 hh hh'
  have h_step_28278 : 50 * h ≤ η := by nlinarith
  have h_step_12027 : 1 ≤ (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) h_step_52683
  have h_step_52324 : 0 < (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, h_step_23380⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) := by rw [h_step_23380]; exact Real.coe_toNNReal _ (by positivity)
  have h_step_38145 : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one h_step_52324).2 h_step_12027
  have h_step_32173 : (c0 : ℝ) ≤ 1 := by exact_mod_cast h_step_38145
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => nnrealDef_204 aux_sym_899 (nnrealDef_2 η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have h_step_23577 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (measurable_lem_140 η aux_sym_899).comp (measurable_id.div_const _)
  have h_step_33313 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.fld_1267 (μ / (l * Real.exp ((j : ℝ) * h)))
    show (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) ≤ 1 := integral_le_lem_28 he hη aux_sym_600
  have h_step_21305 : ∀ j ∈ Finset.Ico j₁ j₂, w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) (aux_sym_899 ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G aux_sym_899 η _ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) Y b q hreg aux_sym_10160 hL h_step_34078 h_step_40934 hLc hη aux_sym_600 h_step_14866 (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb h_step_34073 hbq (hqz.trans hz)
  have h_step_51467 : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S := by
    intro j hjm
    have h_step_17229 : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg h_step_21294.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg h_step_17229 hI0) h_step_49658) (mul_nonneg h_step_17229 (pow_nonneg h_step_14704.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 h_step_35427 h_step_49658 (by linarith)
    have aux_sym_7858 := mul_le_mul hla h_step_13312 (pow_nonneg h_step_14704.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.AuxNs3528 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j))
      (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁)) ((c0 : ℝ) * (aux_sym_899 ^ c₁ / S)) := fun j hjm =>
    (h_step_21305 j hjm X hX).of_nnreal_lem_322 hS0.le hreg.2.1 (fun P _ _ => of_measurable_nnreal_lem_16 (h_step_23577 j) (h_step_33313 j)) h_step_38145
  have h_step_6903 : ∀ j ∈ Finset.Ico j₁ j₂, w.AuxNs5212 ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j))
      (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => c0 * γ j μ := by
      simpa using sum_mem_of_nnreal_finset_lem_9 {j} c0 γ
    rw [this]
    exact aux_lem_33213 w hS1 hreg.2.1 (of_measurable_log_lem_3 ω hS1 ((h_step_23577 j).const_mul c0)
      (fun μ => mul_le_one' h_step_38145 (h_step_33313 j μ)) (by simpa using hS1) h_step_660) h_step_34073 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (h_step_23577 j).const_mul c0
  have h_step_2978 : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' h_step_38145 (h_step_33313 j μ))
  have h_step_2469 : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact h_step_46499
  have h_step_54592 := of_measurable_log_lem_3 ω hS1 hgm h_step_2978 h_step_2469 h_step_660
  have h_step_47301 : w.AuxNs5212 ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 (γ j))
      (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) := by
    rw [sum_mem_of_nnreal_finset_lem_9]
    exact aux_lem_33213 w hS1 hreg.2.1 h_step_54592 h_step_34073 hX
  have h_step_7394 : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have h_step_6083 : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := h_step_7394.trans h_step_28294
  have h_step_39061 : 2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := mul_le_mul_of_nonneg_left h_step_6083 h_step_37854.le
      _ = (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) ^ 2 := by ring
  have h_step_27561 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (h_step_51467 j hjm).1 h_step_32173).trans (h_step_51467 j hjm).2).trans (h_step_39061.trans haG)
  have h_step_11613 : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (h_step_51467 j hjm).1 h_step_32173).trans (h_step_51467 j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ h_step_46499)
          (mul_nonneg (mul_nonneg (by norm_num) h_step_37854.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := mul_le_mul_of_nonneg_left h_step_28294 h_step_37854.le
      _ ≤ G := by rw [← sq]; exact haG
  have aux_sym_4735 : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (aux_sym_899 ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg h_step_14704.le _) hS0.le) h_step_32173).trans ((div_le_one hS0).2 h_step_13312)
  have hsum := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs3528.aux_sym_39 hreg (Finset.Ico j₁ j₂) (hcard ▸ h_step_46499) h_step_6903 h_step_47301 h_step_27561 h_step_11613 aux_sym_4735 hA
  rw [sum_mem_of_nnreal_finset_lem_9] at hsum
  have aux_sym_1515 : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have h_step_22666 : ∀ μ, ((logDef_107 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = logDef_107 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (aux_le_lem_8441 he hη aux_sym_600 hh hh' j₁ j₂ μ)
  have h_step_29070 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have h_step_29774 : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul aux_sym_600 aux_sym_600 hη.le (by norm_num)
    rw [sq]; linarith
  have h_step_9996 : (auxDef_1837 η h : ℝ) * h ≤ η + h := by
    have h1 : (auxDef_1837 η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have h_step_14099 : Real.log ((l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - auxDef_1837 η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ h_step_21294.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - auxDef_1837 η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (auxDef_1837 η h) : (0 : ℝ) ≤ auxDef_1837 η h)]) hh.le)) h_step_21294.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have h_step_33842 := of_measurable_log_lem_3 ω hS1 (measurable_lem_115 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (aux_le_lem_8970 he hη aux_sym_600 hh hh' j₁ j₂ μ)) (by simpa using hS1) h_step_660
  have h_step_33586 := hsum.of_nnreal_sum_lem_2 h_step_54592 h_step_33842 hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.aux_sym_6029, Finset.range_one, aux_sym_8013, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) / (l * Real.exp (((j₁ : ℝ) - auxDef_1837 η h) * h))) :=
          AuxNs5138.le_of_prime_nnreal_lem (mul_pos h_step_21294 (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [aux_sym_1515, h_step_22666]
            exact AuxNs5138.exp_finset_le_lem_6 he hη aux_sym_600 hh hh' h_step_21294 j₁ j₂ μ) (fun μ aux_sym_8036 => by
            refine AuxNs5138.exp_mem_of_finset_sum_lem he hη aux_sym_600 hh hh' h_step_21294 j₁ j₂ μ fun heq => aux_sym_8036 ?_
            apply NNReal.coe_injective
            rw [aux_sym_1515, h_step_22666]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left h_step_14099 (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h_step_29070])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * aux_sym_899 ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) +
        aux_sym_899 ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) ≤
      (∫ μ, logDef_107 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) * h / η ^ 2 := integral_exp_le_lem_24 he hη aux_sym_600 hh hh' h_step_21294 j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + auxDef_1837 η h) * h)) / η :=
    exp_finset_le_lem he hη aux_sym_600 hh hh' h_step_21294 j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) / (finsetSumDef_140 (fun x => (nnrealDef_204 aux_sym_899 (nnrealDef_2 η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg h_step_21294.le (Real.exp_pos _).le) hI0) h_step_52324.le
  refine h_step_33586.mono ?_ ?_
  · rw [hsplit]
    exact aux_le_lem_2096 c₁ hL h_step_37854 hqz h_step_18726 hX1 h1 h2 h_step_14866 h_step_52864
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact aux_le_lem_1968 c₁ hL hS0 hK1 h_step_32173 hh.le hη (Real.sqrt_nonneg _)

end aux_sym_9833.Field.AuxNs305
