module

public import Proofs.ArtinGalois.ArtinGaloisNs38CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000.ConvexMeasureNs306

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38

private theorem measurable_exp_mono_le_lem (P : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem artin_galois_le_lem_2008 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

private theorem integrable_eq_lem_52 {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem measurable_prop_lem_70 {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem convex_measure_le_lem_3900 {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem convex_measure_prop_lem_1416 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1022 (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * ConvexMeasureNs188.rho r i).toNNReal * artinGaloisDef_1354 f 1 η β j μ := by
  simp only [artinGaloisDef_1022, zmodDef_240, sumDef_150, artinGaloisDef_1354, Finset.sum_apply]

private theorem measurable_prop_lem_42 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (artinGaloisDef_1022 (n := n) f 1 η r 1 β i j) := by
  rw [show artinGaloisDef_1022 (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * ConvexMeasureNs188.rho r i).toNNReal * artinGaloisDef_1354 f 1 η β j μ from
    funext (convex_measure_prop_lem_1416 f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => measurable_exp_mono_le_lem _ _ _ _).add
    (Measurable.mul ?_ (measurable_exp_mono_le_lem _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem log_exp_le_lem_114 {β₀ : ℝ} (h_step_hyp_11720 : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem log_le_lem_1288 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : artinGaloisDef_1354 f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold artinGaloisDef_1354 AbelianHeightsNs136.convex_measure_eq_lem_2594 at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22 at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have coeff_ne_zero_of_val_lem : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((h_le_hyp_860 β.1).2 _ coeff_ne_zero_of_val_lem).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem convex_measure_prop_lem_316 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (core_arithmetic_le_lem_14 n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (h_le_hyp_15306 : μ ≤ 3 / 2) :
    (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [convex_measure_prop_lem_1416, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ h_step_hyp_47710 : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast artin_galois_le_lem_2008 _ _ _ _ _
      _ = n := by simp
  have h2 : (artinGaloisDef_1354 f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast artin_galois_le_lem_2008 _ _ _ _ _
  have h3 : 0 ≤ (artinGaloisDef_1354 f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : ConvexMeasureNs188.rho (core_arithmetic_le_lem_14 n) i ≤ (core_arithmetic_le_lem_14 n : ℝ) / 2 := by
    unfold ConvexMeasureNs188.rho
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have matrix_linear_exists_lem_1318 : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have core_arithmetic_eq_lem_1284 : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (core_arithmetic_le_lem_14 n : ℝ) / 2 := by positivity
  have hc : max ((core_arithmetic_le_lem_14 n : ℝ) / 2 + (1 - 2 / 3 * μ) * ConvexMeasureNs188.rho (core_arithmetic_le_lem_14 n) i) 0 ≤ core_arithmetic_le_lem_14 n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * ConvexMeasureNs188.rho (core_arithmetic_le_lem_14 n) i ≤ (1 - 2 / 3 * μ) * ((core_arithmetic_le_lem_14 n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ matrix_linear_exists_lem_1318
    nlinarith
  have h_eq_hyp_2206 : (core_arithmetic_le_lem_14 n : ℝ) = 50 * n := by unfold core_arithmetic_le_lem_14; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem exp_sum_integral_mem_lem {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t))
    (hn : 1 ≤ n) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (artinGaloisDef_1354 f 1 η β j μ : ℝ) / 1) +
        (core_arithmetic_le_lem_14 n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact integrable_eq_lem_52 ha hb _ _
  have h_eq_hyp_5670 : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (artinGaloisDef_1354 f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (measurable_exp_mono_le_lem _ _ _ _) fun μ => artin_galois_le_lem_2008 _ _ _ _ _
  have h_step_hyp_59778 : ∀ (i : Fin (core_arithmetic_le_lem_14 n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (measurable_prop_lem_70 (measurable_prop_lem_42 f η _ β i j) α) fun μ => convex_measure_le_lem_3900 _ _ _ _
  have hsupp : ∀ j' μ, artinGaloisDef_1354 f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := log_le_lem_1288 f h_le_hyp_860 hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (log_le_lem_1288 f h_le_hyp_860 hη β j' μ h0).1] at this
    linarith [log_exp_le_lem_114 h_step_hyp_11720]
  have matrix_linear_exists_lem_288 : Set.EqOn
      (fun μ => ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) * ((artinGaloisDef_1354 f 1 η β j μ : ℝ) / 1) +
        (core_arithmetic_le_lem_14 n + 1) * ∑ k' : Fin n, (artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have h_le_hyp_15306 : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact log_exp_le_lem_114 h_step_hyp_11720)
    simp only [div_one]
    have hK : ∀ i : Fin (core_arithmetic_le_lem_14 n + 1), (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (convex_measure_prop_lem_316 f η β i j hμ1 h_le_hyp_15306).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => sum_mem_lem_274 core_arithmetic_le_lem_1142 _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (core_arithmetic_le_lem_14 n + 1), (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ((core_arithmetic_le_lem_14 n - i : ℕ) : ℝ)) * (artinGaloisDef_1354 f 1 η β j μ : ℝ) +
          (core_arithmetic_le_lem_14 n + 1) * ∑ k' : Fin n, (artinGaloisDef_1354 f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, convex_measure_prop_of_sum_lem_6 f (core_arithmetic_le_lem_14 n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [CoreArithmeticNs1442, coreArithmeticDef_1914, sumDef_150, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [artinGaloisDef_1354]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (core_arithmetic_le_lem_14 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (artinGaloisDef_1022 (n := n) f 1 η (core_arithmetic_le_lem_14 n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => h_step_hyp_59778 i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => h_step_hyp_59778 i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc matrix_linear_exists_lem_288]
  clear e1 matrix_linear_exists_lem_288 h_step_hyp_59778 hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((h_eq_hyp_5670 β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => h_eq_hyp_5670 _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => h_eq_hyp_5670 _]

theorem sum_mem_lem_978 {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000.ConvexMeasureNs306
