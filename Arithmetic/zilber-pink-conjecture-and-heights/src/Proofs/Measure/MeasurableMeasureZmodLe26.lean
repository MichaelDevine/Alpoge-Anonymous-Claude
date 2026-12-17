module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureNnreal17
public import Proofs.Measure.MeasureNnrealEq3
public import Proofs.Measure.MeasurableMeasureZmodSubset2
public import Proofs.Measure.MeasureZmodPrimeEq70
public import Proofs.ZMod.ZmodNnrealCardLe2
public import Proofs.Measure.MeasureZmodNnreal31
public import Proofs.Measure.MeasurableMeasureZmodLe31
public import Proofs.Measure.MeasurableMeasureLog8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069

set_option maxHeartbeats 800000 in
theorem AuxNs1686.measurable_log_le_lem_2 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686) (ω : AuxNs26) (S G L l η : ℝ) (q₁ : ℕ) [NeZero q₁]
    (U : ℝ → ℝ≥0),
    AuxNs6363 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁) →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    ∃ f : Nat.Primes → ℝ → ℝ≥0, (∀ P, Measurable (f P)) ∧ (∀ P μ, (f P μ : ℝ) ≤ 3) ∧
      (∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * auxDef_12793 η (μ / l)).toNNReal) ∧
      w.AuxNs346 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) (fun _ => q₁) (l * L ^ c) (700 / S) := by
  obtain ⟨c₂, hc₂⟩ := AuxNs1686.measurable_zmod_le_lem_2 c₀
  refine ⟨c₂ + 1, ?_⟩
  intro w ω S G L l η q₁ _ U hreg hL aux_sym_9614 hPL hLc h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244 hη h_step_45508 h_step_44797 hl hP h_step_26360 h_step_14736 aux_sym_8118 h_step_46199 h
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1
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
  obtain ⟨X, hX, -⟩ := aux_lem_9289 (ZMod q₁) (Z := fun _ : aux_sym_1797 => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY, hYX⟩ := aux_lem_9289 (ZMod aux_sym_1177) hX.1
  have hXY : AuxNs2909 (aux_sym_352 X Y) := aux_sym_3104.2 ⟨hX, hY, hYX.symm⟩
  have h_step_41530 : ∀ P ∈ ω.S, ∃ h_step_14459 γ₂ : ℝ → ℝ≥0, Measurable h_step_14459 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_14459 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_step_14459 μ - aux_sym_1256.aux_sym_153 η l = aux_sym_1256.aux_sym_18 η l μ) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.zmodNnrealDef_18 P h_step_14459 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmodNnrealDef_18 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) :=
    fun P hP' => w.measurable_zmod_le_lem_3 (hP P hP').1 (w.aux_sym_545.1 P) hη h_step_45508 hl (hP P hP').2 h_step_14736 aux_sym_8118 h_step_46199
  choose! h_step_14459 γ₂ hγ using h_step_41530
  classical
  set f : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aux_sym_23 (P : ℕ) (h_step_14459 P) μ / l.toNNReal) else 0
    with h_step_21895
  set g : Nat.Primes → ℝ → ℝ≥0 := fun P => if P ∈ ω.S then (fun μ => aux_sym_23 (P : ℕ) (γ₂ P) μ / l.toNNReal) else 0
    with h_step_45057
  have h_step_55473 : ∀ P : Nat.Primes, ∀ γ : ℝ → ℝ≥0, Measurable γ → Measurable (aux_sym_23 (P : ℕ) γ) := by
    intro P γ h_step_23577
    unfold aux_sym_23
    rw [w.aux_sym_545.1 P]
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
    exact eq_of_nnreal_lem_184 (w.aux_sym_545.1 P) hη h_step_45508 hl (hP P hP').2 (hγ P hP').2.2.2.2.1 μ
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
                 (fun v => l.toNNReal • w.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          l.toNNReal • (w.aux_sym_2265 P (f P) (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.aux_sym_2265 P (g P) (fun ω => e₁ ω + 2 * e₂ ω)) := by
    intro P hP'
    refine ⟨hfm P, hgm P, hfb P, hgb P, fun e₁ e₂ he => ?_⟩
    obtain ⟨h_step_1205, h_step_15217, h_step_33173, h2b, -, h_step_25907⟩ := hγ P hP'
    obtain ⟨aux_sym_8279, h_step_19058⟩ := h_step_3006 P _ h_step_1205 h_step_33173
    obtain ⟨p2, h_step_56089⟩ := h_step_3006 P _ h_step_15217 h2b
    have h_step_16111 : AuxNs2909 (fun ω => e₁ ω + 6 * e₂ ω) := by simpa using hln P e₁ e₂ 6 he
    have aux_sym_8753 : AuxNs2909 (fun ω => e₁ ω + 2 * e₂ ω) := by simpa using hln P e₁ e₂ 2 he
    simp only [h_step_21895, h_step_45057, hP', if_true]
    rw [aux_sym_7451, w.eq_of_zmod_nnreal_lem (hP P hP').1 (w.aux_sym_545.1 P) h_step_17229 aux_sym_8279 h_step_19058 h_step_16111,
      w.eq_of_zmod_nnreal_lem (hP P hP').1 (w.aux_sym_545.1 P) h_step_17229 p2 h_step_56089 aux_sym_8753]
    exact h_step_25907 e₁ e₂ he
  have h_step_55272 : L ^ c₂ ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hLc
  have h_step_16059 := hc₂ w ω S G L l η q₁ aux_sym_1177 U X Y f g hreg hL aux_sym_9614 hPL h_step_55272 h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244 hη h_step_45508 hl hP h_step_26360
    h_step_42834 h_step_26944 hXY h_step_14736 aux_sym_8118 hfg h
  have h_step_38552 : L ≤ S := by
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_38552
  have h_step_40412 : AuxNs2627 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_45244, fun P hP' => ?_⟩
    have := h_step_26360 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_step_41701 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  obtain ⟨hX', hY', h_step_8798⟩ := aux_sym_3104.1 hXY
  have aux_sym_5944 : AuxNs2909 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω) := by
    have h1 := (Indep.aux_sym_4519 hX' h_step_8798 fun y : ZMod aux_sym_1177 => Equiv.addRight (((6 * ((y.val : ℕ) : ℤ) : ℤ)) : ZMod q₁)).1
    have e1 : (fun ω => (Equiv.addRight (((6 * (((Y ω).val : ℕ) : ℤ) : ℤ)) : ZMod q₁)) (X ω)) =
        aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω := by
      funext ω
      simp [aux_sym_76, aux_sym_1850]
    rw [e1] at h1
    exact h1
  have hV₂ : Loc (aux_sym_1850 (aux_sym_76 X fun ω => 2 * aux_sym_1850 Y ω)) :=
    hXY.1.aux_decl_1006 fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e
      simp [aux_sym_76, aux_sym_1850, e.1, e.2]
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
      AuxNs1163 (aux_sym_358 S) (Sum.elim E E')
        (Sum.elim (fun _ => aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) (fun _ => aux_sym_1850 (aux_sym_76 X fun ω => 2 * aux_sym_1850 Y ω))) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (_ : Unit) => aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω) o) (fun o α => E α o)) := by
    intro P hP'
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
    obtain ⟨E₆, E'', hu, hi, h_step_41126, he''⟩ := zmod_le_lem_12 hXY ((P : ℕ) ^ 1) hm₁ h_step_50965
    obtain ⟨h_step_38336, hu'', -⟩ := aux_sym_3104.1 hu
    have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
      rw [pow_one]
      have h7 := (hP P hP').1
      have hnd : ¬ (P : ℕ) ∣ 4 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd)
    set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with h_step_37092
    let e : ℤ × ZMod ((P : ℕ) ^ 1) → ZMod ((P : ℕ) ^ 1) ≃ ZMod ((P : ℕ) ^ 1) := fun w =>
      { toFun := fun b => w.2 - (u : ZMod ((P : ℕ) ^ 1)) * b
        invFun := fun c => ((u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) * (w.2 - c)
        left_inv := fun b => by simp
        right_inv := fun c => by simp }
    have h_step_45126 := Indep.aux_sym_4519 hu'' hi e
    set E₂ : aux_sym_1797 → ZMod ((P : ℕ) ^ 1) := fun ω => E₆ ω - (u : ZMod ((P : ℕ) ^ 1)) * E'' ω with h_step_26162
    have h_step_24277 : AuxNs2909 E₂ := h_step_45126.1
    have h_step_22294 : Indep E₂ (aux_sym_352 (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) E₆) := h_step_45126.2
    have hi₂ : Indep E₆ E₂ := (h_step_22294.mono (aux_lem_22342 _) (aux_sym_2975 _ _)).symm
    have hp : AuxNs2909 (aux_sym_352 E₆ E₂) := aux_sym_3104.2 ⟨h_step_38336, h_step_24277, hi₂⟩
    let aux_sym_1492 : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
      { toFun := fun p => Sum.elim (fun _ => p.1) (fun _ => p.2)
        invFun := fun f => (f (Sum.inl ()), f (Sum.inr ()))
        left_inv := fun p => rfl
        right_inv := fun f => by funext x; cases x <;> rfl }
    have aux_sym_3777 : AuxNs2909 (fun o (α : Unit ⊕ Unit) => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) => E₂) α o) := by
      have := aux_lem_17925 hp aux_sym_1492
      convert this using 2 with o
      funext α
      cases α <;> rfl
    have h_step_43705 : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have h_step_33464 : (0 : ℝ) < aux_sym_1177 := by exact_mod_cast h_step_25210
    have h_step_14798 : (0 : ℝ) < S ^ 20 := by positivity
    have ht : aux_sym_358 S = (S ^ 20)⁻¹ := by unfold aux_sym_358; rw [inv_pow]
    have h_step_1237 : (((P : ℕ) ^ 1 : ℕ) : ℝ) = ((P : ℕ) : ℝ) := by simp
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by have := (hP P hP').1; omega : 1 ≤ (P : ℕ))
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
    have b₃ : 12 * (aux_sym_1177 : ℝ) / q₁ ≤ (S ^ 20)⁻¹ / 2 := by
      rw [div_le_iff₀ h_step_43705]
      have h_step_55551 : (S ^ 20)⁻¹ / 2 * ((aux_sym_1177 : ℝ) * S ^ 40) = (aux_sym_1177 : ℝ) * S ^ 20 / 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_left h_step_26944 (by positivity : (0 : ℝ) ≤ (S ^ 20)⁻¹ / 2)
      have h_step_43846 : (24 : ℝ) ≤ S ^ 20 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith
    have h_step_50486 : aux_sym_297 (fun o => E₆ o ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) o) ≤ aux_sym_358 S := by
      rw [ht]
      have : (S ^ 20)⁻¹ / 100 ≤ (S ^ 20)⁻¹ := by
        have : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
        linarith
      linarith
    have h_step_8582 : aux_sym_297 (fun o => E₂ o ≠ aux_sym_4713 ((P : ℕ) ^ 1) (aux_sym_1850 (aux_sym_76 X fun ω => 2 * aux_sym_1850 Y ω)) o) ≤ aux_sym_358 S := by
      have aux_sym_7560 := zmod_le_lem_43 (E₆ := E₆) (E' := E'') hXY 2 (by norm_num)
      have h_step_14865 : (u : ZMod ((P : ℕ) ^ 1)) = ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) := by
        rw [h_step_37092, ZMod.coe_unitOfCoprime]
      have h_step_25131 : E₂ = fun ω => E₆ ω - ((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1)) * E'' ω := by
        rw [h_step_26162, h_step_14865]
      have h_step_20632 : (aux_sym_76 X fun ω => 2 * aux_sym_1850 Y ω) = aux_sym_76 X fun ω => ((2 : ℕ) : ℤ) * aux_sym_1850 Y ω := by
        simp
      rw [h_step_25131, h_step_20632]
      rw [ht]
      have h0 : (0 : ℝ) ≤ (S ^ 20)⁻¹ := by positivity
      linarith
    refine ⟨fun _ => E₆, fun _ => E₂, ⟨aux_sym_3777, fun α => ?_⟩, ?_⟩
    · cases α with
      | inl _ => exact h_step_50486
      | inr _ => exact h_step_8582
    · refine h_step_22294.mono ?_ ?_
      · intro o o' h
        funext α
        exact h
      · intro o o' h
        simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
        exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩
  have h_step_46039 : (0 : ℝ) ≤ G := by
    have : (0 : ℝ) ≤ l ^ 2 := by positivity
    linarith
  have h_step_47107 : (1 : ℝ) ≤ L ^ c₂ := one_le_pow₀ (by linarith)
  have hB : l * L ^ c₂ ≤ G := by
    have h1 : l * L ^ c₂ ≤ l * S := mul_le_mul_of_nonneg_left h_step_55272 h_step_17229.le
    have h2 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_16026
    have h3 : l * S ≤ l * l := mul_le_mul_of_nonneg_left h2 h_step_17229.le
    nlinarith
  have he : 650 / S ≤ 1 := by
    rw [div_le_one hS0]
    have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
    nlinarith [Real.sqrt_nonneg S]
  have h_step_31071 := AuxNs1686.of_zmod_nnreal_lem_24 hreg h_step_40412 aux_sym_5944 hV₂ h_step_23434 hst hind hB he h_step_16059
  refine h_step_31071.mono' ?_ ?_
  · have h_step_52864 : S ^ 30 ≤ l := by
      have : S ^ 30 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have h1 : S ^ 30 ≤ l * L ^ c₂ := le_trans h_step_52864 (le_mul_of_one_le_right h_step_17229.le h_step_47107)
    have h2 : l * L ^ c₂ * 2 ≤ l * L ^ c₂ * L := mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : l * L ^ (c₂ + 1) = l * L ^ c₂ * L := by ring
    rw [h3]
    linarith
  · have e2 : (650 : ℝ) / S + 1 / S = 651 / S := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hS0.le

end aux_sym_9833
