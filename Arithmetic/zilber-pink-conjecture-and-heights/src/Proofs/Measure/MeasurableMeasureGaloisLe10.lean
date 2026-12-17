module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasureGaloisNumberFieldLe405
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberField265
public import Proofs.Measure.MeasureGaloisNumberField371
public import Proofs.Measure.MeasurableMeasureGaloisLe12
public import Proofs.Measure.MeasureRingHomZmod3
public import Proofs.Measure.MeasureNnreal17
public import Proofs.Measure.MeasureNnrealEq3
public import Proofs.Measure.MeasurableMeasureZmodSubset2
public import Proofs.Measure.MeasureZmodPrimeEq70
public import Proofs.Measure.MeasureMatrixDet35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.Field

set_option maxHeartbeats 800000 in
theorem AuxNs1686.measurable_log_le_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    aux_sym_899 ^ c ≤ S → 100 * aux_sym_899 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ aux_sym_899 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) β (fun _ => q₁) (l * aux_sym_899 ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * auxDef_12793 η (μ / l)).toNNReal) ∧
      w.AuxNs346 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) β (fun _ => q₁) (l * aux_sym_899 ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := AuxNs1686.measurable_zmod_le_lem_2 L c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω β S G aux_sym_899 l η q₁ _ U hreg aux_sym_10160 hL aux_sym_9614 hPL hLc h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244 hη h_step_45508 h_step_44797 hl hP h_step_26360 h_step_14736 aux_sym_8118 h_step_46199 h
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_step_17229 : (0 : ℝ) < l := by linarith
  have aux_sym_8036 : ω.S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := ω.aux_sym_7409
    rw [hemp, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀, h_step_11436⟩ := ω.S.exists_max_image (fun P => (P : ℕ)) aux_sym_8036
  set aux_sym_1177 : ℕ := ⌈4 * ((P₀ : ℕ) : ℝ) * S ^ 20⌉₊ with h_step_40341
  have h_step_42834 : ∀ P ∈ ω.S, 4 * (P : ℝ) * S ^ 20 ≤ aux_sym_1177 := by
    intro P hP'
    have h1 : ((P : ℕ) : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast h_step_11436 P hP'
    have h_step_41701 : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h2 : 4 * ((P : ℕ) : ℝ) * S ^ 20 ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 := by
      apply mul_le_mul_of_nonneg_right _ h_step_41701
      linarith
    exact h2.trans (Nat.le_ceil _)
  have h_step_25210 : 0 < aux_sym_1177 := by
    have := h_step_42834 P₀ hP₀
    have h_step_7542 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hP P₀ hP₀).1
    have : (0 : ℝ) < aux_sym_1177 := lt_of_lt_of_le (by positivity) this
    exact_mod_cast this
  haveI : NeZero aux_sym_1177 := ⟨h_step_25210.ne'⟩
  have h_step_26944 : (aux_sym_1177 : ℝ) * S ^ 40 ≤ q₁ := by
    have h1 : (aux_sym_1177 : ℝ) ≤ 4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 := h_step_26360 P₀ hP₀
    have hP1 : (1 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P₀ hP₀).1; omega : 1 ≤ (P₀ : ℕ))
    have h_step_31637 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
    have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    calc (aux_sym_1177 : ℝ) * S ^ 40 ≤ (4 * ((P₀ : ℕ) : ℝ) * S ^ 20 + 1) * S ^ 40 := by gcongr
      _ = 4 * (((P₀ : ℕ) : ℝ) * S ^ 60) + S ^ 40 := by ring
      _ ≤ 100 * ((P₀ : ℕ) : ℝ) * S ^ 60 := by
        have h_step_14821 : S ^ 40 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have aux_sym_10106 : S ^ 60 ≤ ((P₀ : ℕ) : ℝ) * S ^ 60 := le_mul_of_one_le_left (by positivity) hP1
        nlinarith
      _ ≤ q₁ := h2
  obtain ⟨X, Y, hXY, h_step_44153⟩ := aux_exists_lem_219 (D := w.D) q₁ aux_sym_1177
  have h_step_41530 : ∀ P ∈ ω.S, ∃ h_step_14459 γ₂ : ℝ → ℝ≥0, Measurable h_step_14459 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_14459 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_step_14459 μ - aux_sym_1256.aux_sym_153 η l = aux_sym_1256.aux_sym_18 η l μ) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.aux_sym_345.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.aux_sym_345.zmodNnrealDef_18 P h_step_14459 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.zmodNnrealDef_18 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.aux_sym_345.measurable_zmod_le_lem_3 (hP P hP').1 (w.aux_sym_345.aux_sym_545.1 P) hη h_step_45508 hl (hP P hP').2 h_step_14736 aux_sym_8118 h_step_46199
  choose! h_step_14459 γ₂ hγ using h_step_41530
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aux_sym_23 (P : ℕ) (h_step_14459 P) μ / l.toNNReal) else 0
    with h_step_21895
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aux_sym_23 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with h_step_45057
  have h_step_55473 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (aux_sym_23 (P : ℕ) γ) := by
    intro P γ h_step_23577
    unfold aux_sym_23
    rw [w.aux_sym_345.aux_sym_545.1 P]
    exact h_step_23577.indicator measurableSet_Ioo
  have h_step_42949 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, (∀ μ, (γ μ : ℝ) ≤ 3 * l) → ∀ μ,
      ((aux_sym_23 (P : ℕ) γ μ / l.toNNReal : ℝ≥0) : ℝ) ≤ 3 := by
    intro P γ h_step_19181 μ
    have hc : (aux_sym_23 (P : ℕ) γ μ : ℝ) ≤ 3 * l := by
      unfold aux_sym_23
      by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact h_step_19181 μ
      · rw [Set.indicator_of_notMem h]; simp; linarith
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_step_17229.le, div_le_iff₀ h_step_17229]
    linarith
  have hfm : ∀ P, Measurable (f P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_21895, hP', if_true]
      exact ((h_step_55473 P _ (hγ P hP').1).div_const _)
    · simp only [h_step_21895, hP', if_false]
      exact measurable_const
  have hgm : ∀ P, Measurable (g P) := by
    intro P
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_45057, hP', if_true]
      exact ((h_step_55473 P _ (hγ P hP').2.1).div_const _)
    · simp only [h_step_45057, hP', if_false]
      exact measurable_const
  have hfb : ∀ P μ, (f P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_21895, hP', if_true]
      exact h_step_42949 P _ (hγ P hP').2.2.1 μ
    · simp only [h_step_21895, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hgb : ∀ P μ, (g P μ : ℝ) ≤ 3 := by
    intro P μ
    by_cases hP' : P ∈ ω.S
    · simp only [h_step_45057, hP', if_true]
      exact h_step_42949 P _ (hγ P hP').2.2.2.1 μ
    · simp only [h_step_45057, hP', if_false, Pi.zero_apply, NNReal.coe_zero]; norm_num
  have hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * auxDef_12793 η (μ / l)).toNNReal := by
    intro P hP' μ
    simp only [h_step_21895, hP', if_true]
    exact eq_of_nnreal_lem_184 (w.aux_sym_345.aux_sym_545.1 P) hη h_step_45508 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
  refine ⟨f, hfm, hfb, hf, ?_⟩
  have h_step_3006 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → (∀ μ, (γ μ : ℝ) ≤ 3 * l) →
      aux_sym_5666 (P : ℕ) γ ∧ aux_sym_5666 (P : ℕ) (aux_sym_23 (P : ℕ) γ) := by
    intro P γ h_step_23577 h_step_19181
    have hb : ∀ μ, γ μ ≤ (3 * l).toNNReal := fun μ => (Real.le_toNNReal_iff_coe_le (by linarith)).2 (h_step_19181 μ)
    have hcb : ∀ μ, aux_sym_23 (P : ℕ) γ μ ≤ (3 * l).toNNReal := by
      intro μ
      unfold aux_sym_23
      by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
      · rw [Set.indicator_of_mem h]; exact hb μ
      · rw [Set.indicator_of_notMem h]; exact zero_le
    exact ⟨⟨h_step_23577, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩,
      ⟨h_step_55473 P γ h_step_23577, ⟨(3 * l).toNNReal, by rintro _ ⟨μ, -, rfl⟩; exact hcb μ⟩⟩⟩
  have hln : ∀ P : Nat.Primes, ∀ (e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ)) (c : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
      AuxNs2909 (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) := by
    intro P e₁ e₂ c he
    haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
    have h2 : (fun ω => e₁ ω + (c : ZMod (P : ℕ)) * e₂ ω) = aux_sym_4249.aux_sym_1256.aux_decl_292 e₁ e₂ (c : ℤ) := by
      funext ω
      simp [aux_sym_4249.aux_sym_1256.aux_decl_292]
    rw [h2]
    exact AuxNs284.aux_lem_31063 he _
  have hfg : ∀ P ∈ ω.S, Measurable (f P) ∧ Measurable (g P) ∧ (∀ μ, (f P μ : ℝ) ≤ 3) ∧ (∀ μ, (g P μ : ℝ) ≤ 3) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.aux_sym_345.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.aux_sym_345.aux_sym_2265 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_345.aux_sym_2265 P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨h_step_1205, h_step_15217, h_step_33173, h2b, -, h_step_25907⟩ := hγ P hP'
    obtain ⟨aux_sym_8279, h_step_19058⟩ := h_step_3006 P _ h_step_1205 h_step_33173
    obtain ⟨p2, h_step_56089⟩ := h_step_3006 P _ h_step_15217 h2b
    have h_step_16111 : AuxNs2909 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have aux_sym_8753 : AuxNs2909 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [h_step_21895, h_step_45057, hP', if_true]
    rw [aux_sym_7451, w.aux_sym_345.eq_of_zmod_nnreal_lem (hP P hP').1 (w.aux_sym_345.aux_sym_545.1 P) h_step_17229 aux_sym_8279 h_step_19058 h_step_16111,
      w.aux_sym_345.eq_of_zmod_nnreal_lem (hP P hP').1 (w.aux_sym_345.aux_sym_545.1 P) h_step_17229 p2 h_step_56089 aux_sym_8753]
    exact h_step_25907 e₁ e₂ he
  have h_step_55272 : aux_sym_899 ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_step_16059 := hc₂ w ω β S G aux_sym_899 l η q₁ aux_sym_1177 U X Y f g hreg aux_sym_10160 hL aux_sym_9614 hPL h_step_55272 h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244 hη h_step_45508 hl hP
    h_step_26360 h_step_42834 h_step_26944 hXY h_step_14736 aux_sym_8118 hfg h
  have h_step_38552 : aux_sym_899 ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_38552
  have h_step_40412 : w.AuxNs2627 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_45244, fun P hP' => ?_⟩
    have := h_step_26360 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_step_41701 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have aux_sym_5944 : AuxNs2909 (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) := aux_lem_11775 (w.aux_decl_33 β) hXY 6
  have hV₂ : Loc (w.algHomDef_175 β (w.auxDef_6287 β X fun o => 2 * w.algHomDef_175 β Y o)) := aux_lem_9733 (w.aux_decl_33 β) h_step_44153 2
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have aux_sym_3753 : ∀ h : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (h P)) → (∀ P μ, (h P μ : ℝ) ≤ 3) →
      AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (h P)) := by
    intro h hm hb
    refine ⟨fun P _ => ⟨fun _ => of_measurable_nnreal_lem_8 (hm P) ⟨3, fun μ => ?_⟩, fun _ m μ => ?_⟩, ?_,
      fun P hP' => by simpa using aux_sym_5417 P hP'⟩
    · have := hb P μ
      exact_mod_cast this
    · show ((aux_sym_8013 (h P) m μ : ℝ≥0) : ℝ) ≤ S
      by_cases hm0 : m = 0
      · simp only [aux_sym_8013, hm0, if_true]
        linarith [hb P μ]
      · simp only [aux_sym_8013, hm0, if_false, Pi.zero_apply, NNReal.coe_zero]
        linarith
    · simp only [Fintype.card_unit, Nat.cast_one]
      exact hS1
  have h_step_23434 : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) := aux_sym_3753 f hfm hfb
  have h_step_54592 : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (g P)) := aux_sym_3753 g hgm hgb
  have hst : AuxNs2219 ω S 1
      (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P))) := by
    refine ⟨fun P hP' => ⟨fun α => ?_, fun α m μ => ?_⟩, ?_, fun P hP' => by simpa using aux_sym_5417 P hP'⟩
    · cases α with
      | inl a => exact (h_step_23434.1 P hP').1 a
      | inr a => exact (h_step_54592.1 P hP').1 a
    · cases α with
      | inl a => exact (h_step_23434.1 P hP').2 a m μ
      | inr a => exact (h_step_54592.1 P hP').2 a m μ
    · simp; linarith
  have hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1)),
      w.AuxNs1163 P 1 (aux_sym_358 S) (Sum.elim E E')
        (Sum.elim (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o))
          (fun _ => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 2 * w.algHomDef_175 β Y o))) ∧
        Indep (fun o α => E' α o)
          (aux_sym_352 (fun o (_ : Unit) => w.algHomDef_175 β (w.auxDef_6287 β X fun o => 6 * w.algHomDef_175 β Y o) o) (fun o α => E α o)) := by
    intro P hP'
    have hSp : P ∈ w.aux_sym_5458 := hreg.2.1 hP'
    haveI : NeZero ((P : ℕ) ^ 1) := ⟨by simpa using P.2.ne_zero⟩
    have hm₁ : (P : ℕ) ^ 1 ≤ q₁ := by
      have h := h_step_26360 P hP'
      have h_step_14821 : (1 : ℝ) ≤ S ^ 60 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ q₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ q₁)
    have h_step_50965 : (P : ℕ) ^ 1 ≤ aux_sym_1177 := by
      have h := h_step_42834 P hP'
      have h_step_41701 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
      have : ((P : ℕ) : ℝ) ≤ aux_sym_1177 := by nlinarith [Nat.cast_nonneg (α := ℝ) (P : ℕ)]
      simpa using (by exact_mod_cast this : (P : ℕ) ≤ aux_sym_1177)
    set ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ 1) := w.ring_hom_zmod_fld P hSp 1 with h_step_44124
    have hrd : ∀ a, w.aux_sym_3555 P 1 a = ρ a := fun a => w.aux_lem_6856 hSp 1 a
    have hρ : ∃ j, IsUnit (ρ (w.aux_decl_33 β j)) := by
      obtain ⟨j, hj⟩ := w.aux_exists_lem_62 hSp β 1
      exact ⟨j, by rw [← hrd]; exact hj⟩
    obtain ⟨E₆, E', hu, hi, h_step_41126, aux_sym_7719⟩ := zmod_le_of_ring_hom_lem_2 (w.aux_decl_33 β) hXY ρ hρ hm₁ h_step_50965
    have h_step_43705 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_step_33464 : (0 : ℝ) < aux_sym_1177 := by exact_mod_cast h_step_25210
    have h_step_14798 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : aux_sym_358 S = (S ^ 20)⁻¹ := by unfold aux_sym_358; rw [inv_pow]
    have h_step_1237 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have b₁ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 100 := by
      rw [h_step_1237, div_le_iff₀ h_step_43705]
      have h := h_step_26360 P hP'
      have h_step_31637 : (1 : ℝ) ≤ S ^ 40 := one_le_pow₀ (by linarith)
      have h_step_26710 : (S ^ 20)⁻¹ / 100 * (100 * ((P : ℕ) : ℝ) * S ^ 60) = ((P : ℕ) : ℝ) * S ^ 40 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 100)
      have h_step_32314 : ((P : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) * S ^ 40 := le_mul_of_one_le_right (by linarith) h_step_31637
      linarith
    have b₂ : (((P : ℕ) ^ 1 : ℕ) : ℝ) / aux_sym_1177 ≤ (S ^ 20)⁻¹ / 4 := by
      rw [h_step_1237, div_le_iff₀ h_step_33464]
      have h := h_step_42834 P hP'
      have aux_sym_7247 : (S ^ 20)⁻¹ / 4 * (4 * ((P : ℕ) : ℝ) * S ^ 20) = ((P : ℕ) : ℝ) := by
        field_simp
      have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 4)
      linarith
    have b₃ : 12 * (Fintype.card w.D : ℝ) * (aux_sym_1177 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_step_43705]
      have hd : (Fintype.card w.D : ℝ) ≤ S := hreg.aux_lem_451
      have h_step_55551 : (S ^ 20)⁻¹ / 2 * ((aux_sym_1177 : ℝ) * S ^ 40) = (aux_sym_1177 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have h_step_9170 : (24 : ℝ) ≤ S ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have aux_sym_7247 : S ^ 20 = S * S ^ 19 := by ring
      have h_step_43846 : 24 * S ≤ S ^ 20 := by rw [aux_sym_7247]; nlinarith
      have := mul_le_mul_of_nonneg_left h_step_26944 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      calc 12 * (Fintype.card w.D : ℝ) * (aux_sym_1177 : ℝ) ≤ 12 * S * aux_sym_1177 := by gcongr
        _ ≤ (aux_sym_1177 : ℝ) * S ^ 20 / 2 := by nlinarith
        _ ≤ (S ^ 20)⁻¹ / 2 * q₁ := by rw [← h_step_55551]; exact this
    have hτ : aux_sym_297 (fun ω => E₆ ω ≠ ρ (aux_sym_1850 (w.aux_decl_33 β) (auxDef_3892 (w.aux_decl_33 β) (X ω) (6 * aux_sym_1850 (w.aux_decl_33 β) (Y ω))))) +
        aux_sym_297 (fun ω => E' ω ≠ ρ (aux_sym_1850 (w.aux_decl_33 β) (Y ω))) + 12 * Fintype.card w.D * (aux_sym_1177 : ℝ) / q₁ ≤ aux_sym_358 S := by
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    obtain ⟨hH, hI⟩ := of_ring_hom_zmod_lem_3 (w.aux_decl_33 β) hXY (hP P hP').1 ρ hu hi hτ
    have h2 : (((2 : ℕ) : ℤ) : 𝓞 L) = 2 := by norm_num
    simp only [h2] at hH
    refine ⟨fun _ => E₆, fun _ o => E₆ o - 4 * E' o, ?_, hI⟩
    unfold AuxNs1686.AuxNs1163
    refine ⟨hH.1, fun α => ?_⟩
    simp only [hrd]
    cases α with
    | inl a => exact hH.2 (Sum.inl a)
    | inr a => exact hH.2 (Sum.inr a)
  have h_step_46039 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_step_47107 : (1 : ℝ) ≤ aux_sym_899 ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * aux_sym_899 ^ c₂ ≤ G := by
    have h1 : l * aux_sym_899 ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_step_55272 h_step_17229.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_16026
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 h_step_17229.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_step_31071 := AuxNs1686.of_zmod_nnreal_lem_24 hreg h_step_40412 aux_sym_5944 hV₂ h_step_23434 hst hind hB he h_step_16059
  refine h_step_31071.mono ?_ ?_
  · have h_step_52864 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * aux_sym_899 ^ c₂ := le_trans h_step_52864 (le_mul_of_one_le_right h_step_17229.le h_step_47107)
    have h2 : l * aux_sym_899 ^ c₂ * 2 ≤ l * aux_sym_899 ^ c₂ * aux_sym_899 := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * aux_sym_899 ^ (c₂ + 1) = l * aux_sym_899 ^ c₂ * aux_sym_899 := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end aux_sym_9833.Field.AuxNs305
