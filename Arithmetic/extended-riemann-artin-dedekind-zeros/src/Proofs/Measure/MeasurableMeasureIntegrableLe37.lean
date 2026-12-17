module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Measure.MeasureFilterDistEq11
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs4867

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem integral_le_of_measurable_exp_lem {g : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.fld_2271
  have h_step_47962 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.fld_2681; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have h_step_48525 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have aux_sym_706 : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg aux_sym_706]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_step_47962, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_step_47962)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def expDef_31 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : aux_sym_6503 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + aux_sym_2565
  fld_2271 := mul_pos g.fld_2271 (Real.exp_pos _)
  fld_2681 := g.fld_2681
  fld_1681 := g.fld_1681

theorem exp_eq_lem_38 {g : aux_sym_6503} {i₀ kl aux_sym_2565 : ℕ} (aux_sym_8910 : kl ≤ i₀) :
    Set.Ioc (expDef_31 g i₀ kl aux_sym_2565).β ((expDef_31 g i₀ kl aux_sym_2565).β *
      Real.exp ((expDef_31 g i₀ kl aux_sym_2565).K * (expDef_31 g i₀ kl aux_sym_2565).η)) = auxDef_568 g i₀ kl aux_sym_2565 := by
  unfold auxDef_568 expDef_31
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub aux_sym_8910]
  ring

theorem aux_le_lem_3197 {g : aux_sym_6503} {n i₀ kl aux_sym_2565 : ℕ} {ε : ℝ} (aux_sym_8910 : kl ≤ i₀) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1 / 10)
    (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊) (h_step_9585 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    integralNnrealFinsetDef n (Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))) (Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (expDef_31 g i₀ kl aux_sym_2565).β ((expDef_31 g i₀ kl aux_sym_2565).β *
      Real.exp ((expDef_31 g i₀ kl aux_sym_2565).K * (expDef_31 g i₀ kl aux_sym_2565).η)) → Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [exp_eq_lem_38 aux_sym_8910] at hμ
    simp only [Cone.auxDef_5939]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.auxDef_5939]
    split_ifs
    · by_cases h : μ ∈ auxDef_568 g i₀ kl aux_sym_2565 <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.auxDef_5939]
    split_ifs
    · exact measurable_const.indicator (by unfold auxDef_568; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((expDef_31 g i₀ kl aux_sym_2565).K : ℝ) * (expDef_31 g i₀ kl aux_sym_2565).η ≤ ε⁻¹ := by
    have hη := g.fld_2681
    have h_step_21851 := g.fld_1681
    have h_step_28972 : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have h_step_17229 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have aux_sym_2961 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have aux_sym_7560 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [h_step_9585]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_17229 hη.le)
    have aux_sym_514 : (aux_sym_2565 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [h_step_22961]
      exact Nat.ceil_lt_add_one (div_nonneg h_step_42120 hη.le)
    show ((kl + aux_sym_2565 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold integralNnrealFinsetDef
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.auxDef_5939 n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (integral_le_of_measurable_exp_lem hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem le_of_zmod_nnreal_lem_27 {w : aux_sym_9833.AuxNs1686} {sc sc' : AuxStruct286} {g : aux_sym_6503} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hT : aux_sym_7357.auxDef_12108 sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.AuxNs3805 sc' q (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))))
    {Z : aux_sym_1797 → ZMod q} (aux_sym_5944 : AuxNs2909 Z) : aux_sym_2804 (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨h_step_962, -, h_step_14050⟩ := hT
  have aux_sym_4595 := (aux_sym_7357.aux_sym_7504.small sc'.T sc'.e h_step_962 h_step_14050).1
  have h1 := (abs_le.1 (J.le_of_nnreal_lem_24 w aux_sym_5944)).2
  have h2 := aux_le_lem_3197 (n := sc'.n) hS.aux_sym_6709 hS.ε_pos hS.aux_sym_4997 hS.log_fld_28 hS.aux_sym_9750
  have hΘ := hS.aux_sym_1209
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.fld_1960 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : aux_sym_2804 (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := aux_sym_6881 (J.Y Z)
  nlinarith

theorem nnreal_finset_le_of_zmod_lem {w : aux_sym_9833.AuxNs1686} {sc sc' : AuxStruct286} {g : aux_sym_6503} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hT : aux_sym_7357.auxDef_12108 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))))
    (j : AuxStruct196 κ m → Fin (m + 1)) (Z : aux_sym_1797 → ∀ α : AuxStruct196 κ m, ZMod (Q' (j α))) (aux_sym_5944 : ∀ α, AuxNs2909 fun o => Z o α) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun α : AuxStruct196 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (aux_sym_10207.AuxNs5264.sum_le_lem_402 _ _).trans ?_
  have hΘ := hS.aux_sym_1209
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ := hS.fld_2473
  have aux_sym_805 : ∀ α : AuxStruct196 κ m, aux_sym_2804 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [aux_eq_lem_14871]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (le_of_zmod_nnreal_lem_27 hS hT hn (K (j α)) (aux_sym_5944 α)) (aux_sym_6881 _) (by linarith)
  have h_step_24126 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_step_34892 : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have aux_sym_8407 : Θ + 1 ≤ 2 * Θ := by linarith
    have h_step_23845 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : AuxStruct196 κ m, aux_sym_2804 (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : AuxStruct196 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => aux_sym_805 α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right h_step_24126 (by positivity)
    _ ≤ Θ ^ 5 := h_step_34892

theorem le_of_nnreal_indicator_lem {w : aux_sym_9833.AuxNs1686} {sc sc' : AuxStruct286} {g : aux_sym_6503} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hT : aux_sym_7357.auxDef_12108 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))))
    (v : AuxNs269) (X : aux_sym_1797 → aux_sym_2880 (κ := κ) Q') (hX : AuxNs2909 X) :
    aux_sym_2804 ((nnrealDef_22 (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact nnreal_finset_le_of_zmod_lem hS hT hn K (fun α => α.2) (fun o => aux_decl_229 b (X o))
      ((aux_iff_lem_1763 (E := fun α o => aux_decl_229 (κ := κ) b (X o) α)).1
        (AuxNs207.aux_lem_24513 (aux_lem_11283 (aux_bijective_lem_53 b)) X hX)).1
  | none =>
    exact nnreal_finset_le_of_zmod_lem hS hT hn K (fun α => Fin.rev α.2) (fun o => zmodDef_267 (X o))
      ((aux_iff_lem_1763 (E := fun α o => zmodDef_267 (X o) α)).1
        (AuxNs207.aux_lem_24513 (aux_lem_11283 aux_bijective_lem_32) X hX)).1

end aux_sym_10207.Filter.AuxNs4867
