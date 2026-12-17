module

public import Proofs.Measure.MeasureGaloisIntermediateField3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327.MeasurableMeasureNs13

open aux_sym_10207 aux_sym_10207.AuxNs214

private theorem measurable_lem_25 (P : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (aux_sym_2427.aux_sym_3831 P h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem aux_le_lem_5745 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 g) h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2427.aux_decl_583
  split_ifs <;> simp

private theorem integrable_lem_24 {φ : ℝ → ℝ≥0} (hφ : Measurable φ) {C : ℝ≥0} (hC : ∀ μ, φ μ ≤ C)
    (a b : ℝ) : MeasureTheory.IntegrableOn (fun μ => (φ μ : ℝ)) (Set.Ioc a b) := by
  refine MeasureTheory.Integrable.mono' (g := fun _ => (C : ℝ))
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun μ => ?_)
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC μ

private theorem measurable_of_nnreal_lem_13 {D : ℕ} {Θ : ℝ} {a : ℕ → ℝ → ℝ≥0} {j : ℕ} (ha : Measurable (a j)) (α : ℕ) :
    Measurable (slice D Θ a α j) := by
  show Measurable fun μ => min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))
  exact measurable_const.min
    (((measurable_const.mul (measurable_coe_nnreal_real.comp ha)).div_const Θ).sub_const _).real_toNNReal

private theorem le_of_nnreal_lem_179 {D : ℕ} {Θ : ℝ} (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : slice D Θ a α j μ ≤ 1 :=
  min_le_left _ _

private theorem sum_eq_lem_736 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    auxDef_8707 (n := n) f 1 η r 1 β i j μ = (∑ k' : Fin n, aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * AuxNs829.aux_sym_7793 r i).toNNReal * aux_sym_9270 f 1 η β j μ := by
  simp only [auxDef_8707, nnrealDef_140, nnrealSumDef_2, aux_sym_9270, Finset.sum_apply]

private theorem measurable_lem_97 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (r : ℕ) (β : Fin N × Fin n × Fin M)
    (i : Fin (r + 1)) (j : ℕ) : Measurable (auxDef_8707 (n := n) f 1 η r 1 β i j) := by
  rw [show auxDef_8707 (n := n) f 1 η r 1 β i j = fun μ => (∑ k' : Fin n, aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ) +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * 1)) * AuxNs829.aux_sym_7793 r i).toNNReal * aux_sym_9270 f 1 η β j μ from
    funext (sum_eq_lem_736 f η r β i j)]
  refine (Finset.measurable_sum _ fun k' _ => measurable_lem_25 _ _ _ _).add
    (Measurable.mul ?_ (measurable_lem_25 _ _ _ _))
  exact (measurable_const.add ((measurable_const.sub ((measurable_id.const_mul 2).div_const _)).mul_const
    _)).real_toNNReal

private theorem exp_le_lem_174 {β₀ : ℝ} (h_step_10314 : β₀ ≤ 1 / 100) : Real.exp β₀ ≤ 3 / 2 := by
  have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this ⊢
    linarith
  calc Real.exp β₀ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = 3 / 2 := Real.exp_log (by norm_num)

private theorem aux_le_lem_8368 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t))
    (hη : 0 < η) (β : Fin N × Fin n × Fin M) (j : ℕ) (μ : ℝ) (h0 : aux_sym_9270 f 1 η β j μ ≠ 0) :
    0 < μ ∧ Real.log μ ≤ β₀ := by
  unfold aux_sym_9270 aux_sym_2427.aux_sym_3831 at h0
  by_cases hμ : 0 < μ
  · rw [if_pos hμ] at h0
    refine ⟨hμ, ?_⟩
    unfold aux_sym_2427.aux_decl_583 at h0
    by_cases hj : j < f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) - β.2.1
    · have aux_sym_8036 : f β.1 (⌈Real.log (μ / 1) / η⌉ - 1) ≠ 0 := by omega
      have h2 := ((h_step_3053 β.1).2 _ aux_sym_8036).2
      have h3 : Real.log (μ / 1) / η ≤ ⌈Real.log (μ / 1) / η⌉ :=   Int.le_ceil _
      rw [div_one] at h2 h3
      rw [div_le_iff₀ hη] at h3
      push_cast at h2
      linarith
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  · rw [if_neg hμ] at h0
    exact absurd rfl h0

private theorem aux_le_lem_1671 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (η : ℝ) (β : Fin N × Fin n × Fin M)
    (i : Fin (aux_sym_74 n + 1)) (j : ℕ) {μ : ℝ} (hμ1 : 1 < μ) (h_step_55639 : μ ≤ 3 / 2) :
    (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i j μ : ℝ) ≤ 51 * n := by
  rw [sum_eq_lem_736, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal']
  have h1 : ∑ k' : Fin n, (aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ : ℝ) ≤ n := by
    calc _ ≤ ∑ h_step_42205 : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k' _ => by exact_mod_cast aux_le_lem_5745 _ _ _ _ _
      _ = n := by simp
  have h2 : (aux_sym_9270 f 1 η β j μ : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_5745 _ _ _ _ _
  have h3 : 0 ≤ (aux_sym_9270 f 1 η β j μ : ℝ) := NNReal.coe_nonneg _
  have hρ : AuxNs829.aux_sym_7793 (aux_sym_74 n) i ≤ (aux_sym_74 n : ℝ) / 2 := by
    unfold AuxNs829.aux_sym_7793
    have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have e : 2 * μ / (3 * 1) = 2 / 3 * μ := by ring
  rw [e]
  have aux_sym_9449 : 0 ≤ 1 - 2 / 3 * μ := by linarith
  have aux_sym_799 : 1 - 2 / 3 * μ ≤ 1 := by linarith
  have hr0 : (0 : ℝ) ≤ (aux_sym_74 n : ℝ) / 2 := by positivity
  have hc : max ((aux_sym_74 n : ℝ) / 2 + (1 - 2 / 3 * μ) * AuxNs829.aux_sym_7793 (aux_sym_74 n) i) 0 ≤ aux_sym_74 n := by
    refine max_le ?_ (Nat.cast_nonneg _)
    have h4 : (1 - 2 / 3 * μ) * AuxNs829.aux_sym_7793 (aux_sym_74 n) i ≤ (1 - 2 / 3 * μ) * ((aux_sym_74 n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hρ aux_sym_9449
    nlinarith
  have h_step_12771 : (aux_sym_74 n : ℝ) = 50 * n := by unfold aux_sym_74; push_cast; ring
  have h5 := mul_le_mul hc h2 h3 (Nat.cast_nonneg _)
  linarith

theorem integral_exp_mem_lem {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (h_step_3053 : ∀ t, auxDef_10122 β₀ η n (f t))
    (hn : 1 ≤ n) (h_step_10314 : β₀ ≤ 1 / 100) (hη : 0 < η) (D : ℕ) (β : Fin N × Fin n × Fin M) (j : ℕ) :
    ∑ i : Fin (aux_sym_74 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i) α j μ : ℝ) / 1 =
      D / (64 * n) * ((∑ i : Fin (aux_sym_74 n + 1), ((aux_sym_74 n - i : ℕ) : ℝ)) *
          (∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (aux_sym_9270 f 1 η β j μ : ℝ) / 1) +
        (aux_sym_74 n + 1) * ∑ k' : Fin n, ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_1930 : (0 : ℝ) < 64 * n := by linarith
  have hint : ∀ a : ℕ → ℝ → ℝ≥0, Measurable (a j) → (∀ μ, a j μ ≤ 1) →
      MeasureTheory.IntegrableOn (fun μ => (a j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro a ha hb
    simp only [div_one]
    exact integrable_lem_24 ha hb _ _
  have h_step_32617 : ∀ β' : Fin N × Fin n × Fin M,
      MeasureTheory.IntegrableOn (fun μ => (aux_sym_9270 f 1 η β' j μ : ℝ) / 1) (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun β' => hint _ (measurable_lem_25 _ _ _ _) fun μ => aux_le_lem_5745 _ _ _ _ _
  have h_step_52889 : ∀ (i : Fin (aux_sym_74 n + 1)) (α : ℕ), MeasureTheory.IntegrableOn
      (fun μ => (slice D (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i) α j μ : ℝ) / 1)
      (Set.Ioc 1 (1 * Real.exp β₀)) :=
    fun i α => hint _ (measurable_of_nnreal_lem_13 (measurable_lem_97 f η _ β i j) α) fun μ => le_of_nnreal_lem_179 _ _ _ _
  have hsupp : ∀ j' μ, aux_sym_9270 f 1 η β j' μ ≠ 0 → μ ≤ 3 * 1 := by
    intro j' μ h0
    obtain ⟨-, h1⟩ := aux_le_lem_8368 f h_step_3053 hη β j' μ h0
    have := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (aux_le_lem_8368 f h_step_3053 hη β j' μ h0).1] at this
    linarith [exp_le_lem_174 h_step_10314]
  have aux_sym_2202 : Set.EqOn
      (fun μ => ∑ i : Fin (aux_sym_74 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i) α j μ : ℝ) / 1)
      (fun μ => D / (64 * n) * ((∑ i : Fin (aux_sym_74 n + 1), ((aux_sym_74 n - i : ℕ) : ℝ)) * ((aux_sym_9270 f 1 η β j μ : ℝ) / 1) +
        (aux_sym_74 n + 1) * ∑ k' : Fin n, (aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ : ℝ) / 1)) (Set.Ioc 1 (1 * Real.exp β₀)) := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ.1
    have h_step_55639 : μ ≤ 3 / 2 := hμ.2.trans (by rw [one_mul]; exact exp_le_lem_174 h_step_10314)
    simp only [div_one]
    have hK : ∀ i : Fin (aux_sym_74 n + 1), (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i j μ : ℝ) ≤ 64 * n := fun i =>
      (aux_le_lem_1671 f η β i j hμ1 h_step_55639).trans (by linarith)
    rw [Finset.sum_congr rfl fun i _ => finset_sum_eq_of_nnreal_lem_5 aux_sym_1930 _ j μ (hK i), ← Finset.sum_div,
      ← Finset.mul_sum]
    have hsum : (∑ i : Fin (aux_sym_74 n + 1), (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i j μ : ℝ)) =
        (∑ i : Fin (aux_sym_74 n + 1), ((aux_sym_74 n - i : ℕ) : ℝ)) * (aux_sym_9270 f 1 η β j μ : ℝ) +
          (aux_sym_74 n + 1) * ∑ k' : Fin n, (aux_sym_9270 f 1 η (β.1, k', β.2.2) j μ : ℝ) := by
      rw [← NNReal.coe_sum, sum_eq_lem_131 f (aux_sym_74 n) one_pos β hsupp j μ, NNReal.coe_sum]
      simp only [aux_sym_3673, nnrealDef_146, nnrealSumDef_2, Finset.sum_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simp only [aux_sym_9270]
      push_cast
      ring
    rw [hsum]
    ring
  have e1 : ∑ i : Fin (aux_sym_74 n + 1), ∑ α ∈ Finset.range D,
        ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (slice D (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i) α j μ : ℝ) / 1 =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), ∑ i : Fin (aux_sym_74 n + 1), ∑ α ∈ Finset.range D,
        (slice D (64 * n) (auxDef_8707 (n := n) f 1 η (aux_sym_74 n) 1 β i) α j μ : ℝ) / 1 := by
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun α _ => h_step_52889 i α]
    exact Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_finset_sum _ fun α _ => h_step_52889 i α).symm
  rw [e1, MeasureTheory.setIntegral_congr_fun measurableSet_Ioc aux_sym_2202]
  clear e1 aux_sym_2202 h_step_52889 hint hsupp
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add ((h_step_32617 β).const_mul _)
      ((MeasureTheory.integrable_finset_sum _ fun k' _ => h_step_32617 _).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finset_sum _ fun k' _ => h_step_32617 _]

theorem sum_eq_of_finset_lem_81 {ι : Type} (s : Finset ι) (t u : Finset ℕ) (F : ι → ℕ → ℕ → ℝ) :
    ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j :=
  calc ∑ i ∈ s, ∑ α ∈ t, ∑ j ∈ u, F i α j = ∑ i ∈ s, ∑ j ∈ u, ∑ α ∈ t, F i α j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j ∈ u, ∑ i ∈ s, ∑ α ∈ t, F i α j := Finset.sum_comm

end aux_sym_10207.AuxNs214.AuxNs2327.MeasurableMeasureNs13
