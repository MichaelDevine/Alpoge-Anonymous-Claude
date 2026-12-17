module

public import Proofs.Measure.MeasureEventuallyFilterLe53
public import Proofs.Measure.MeasureEventuallyFilterLe52
public import Proofs.Measure.MeasureIntegrableIntegralLe58
public import Proofs.Measure.MeasureNumberFieldTendstoLe
public import Proofs.Measure.MeasureIntegralComplexExists3
public import Proofs.Measure.MeasureTendstoEventuallyLe8
public import Proofs.Measure.MeasurableMeasureIntegrable123

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem nnreal_exists_lem {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (auxDef_5374 a α) (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := nnreal_exists_lem_4 ha ha' hα hα'
  exact nnreal_exists_lem_9 (fun k => by fin_cases k <;> norm_num) hL

theorem nnreal_exists_lem_7 :
    ∃ L : NNReal, LipschitzOnWith L auxDef_9133 (Set.Ici 0) := by
  obtain ⟨L, hL⟩ := nnreal_exists_lem_8
  exact nnreal_exists_lem_9 (fun k => by fin_cases k <;> norm_num) hL

theorem integrable_of_continuous_norm_lem_2 {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ioi 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hle : ∀ t ≥ t₀, ‖f t‖ ≤ g t) :
    IntegrableOn f (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀]
  refine IntegrableOn.union ?_ ?_
  · exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine Integrable.mono' (hg.mono_set (Set.Ioi_subset_Ioi ht₀))
      ((hf.mono fun t ht => ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact le_of_lt (lt_of_le_of_lt ht₀ ht)
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => hle t (le_of_lt ht)

theorem integrable_card_lt_lem {Γ : Type*} [Fintype Γ] [Nonempty Γ] {sh : Γ → ℕ → ℝ}
    (h_step_45126 : AuxNs6334 sh) {𝒬 : Set ℕ} (aux_sym_4563 : AuxNs5701 𝒬) {δ : ℝ} (hδ : 0 < δ) (aux_sym_5513 : δ ≤ 1 / 2)
    (h : AuxNs2067 sh 𝒬 δ) (c : Γ) :
    ∃ ℓ : ℝ, ∀ σ < δ, IntegrableOn
      (fun t => |auxDef_5374 (sh c) (1 / Fintype.card Γ) t - ℓ| * rexp (σ * t))
        (Set.Ioi 0) := by
  classical
  have hn : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hα : (0 : ℝ) ≤ 1 / Fintype.card Γ := by positivity
  have hα' : (1 : ℝ) / Fintype.card Γ ≤ 1 := by
    rw [div_le_one hn]
    exact hn1
  set S : Γ → ℝ → ℝ := fun c => auxDef_5374 (sh c) (1 / Fintype.card Γ) with h_step_38171
  set E := auxDef_5374 (fun p => if p.Prime then 1 - ∑ c, sh c p else 0) 0 with hE
  choose aux_sym_2153 h_step_8232 using fun c => nnreal_exists_lem (h_step_45126.1 c) (h_step_45126.aux_lem_507 c) hα hα'
  obtain ⟨aux_sym_6097, h_step_48636⟩ := nnreal_exists_lem_7
  have h_step_41356 := aux_lem_12878 h_step_45126 aux_sym_4563 hδ aux_sym_5513 h
  obtain ⟨h_step_2559, h_step_41150⟩ := integrable_lt_lem_3 hδ aux_sym_5513 h_step_41356
  obtain ⟨C₀, hC₀⟩ := le_of_integrable_nnreal_lem h_step_48636 (by linarith : (0 : ℝ) ≤ δ / 2)
    (h_step_41150 (δ / 2) (by linarith))
  obtain ⟨m, C₁, hC₁⟩ := aux_le_lem_2356 (fun p => (h_step_45126.prime_sum_le_lem p).1)
    (fun p => (h_step_45126.prime_sum_le_lem p).2) h_step_45126.prime_sum_lem
  have hT : ∀ t, 0 ≤ t → ∑ c, S c t = auxDef_9133 t - E t := fun t ht => by
    rw [prime_card_eq_lem h_step_45126 ht]
    ring
  have h_step_41686 : ∀ t, 1 ≤ t →
      |∑ c, S c t - (h_step_2559 - m)| ≤ |auxDef_9133 t - h_step_2559| + |C₁| * (t * rexp (-t)) := by
    intro t ht
    rw [hT t (by linarith)]
    have h2 := hC₁ t ht
    have h3 : C₁ * t * rexp (-t) ≤ |C₁| * (t * rexp (-t)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc |auxDef_9133 t - E t - (h_step_2559 - m)| = |(auxDef_9133 t - h_step_2559) - (E t - m)| := by
          ring_nf
      _ ≤ |auxDef_9133 t - h_step_2559| + |E t - m| := abs_sub _ _
      _ ≤ |auxDef_9133 t - h_step_2559| + |C₁| * (t * rexp (-t)) := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, ∀ t, 1 ≤ t → |∑ c, S c t - (h_step_2559 - m)| ≤ C₂ * rexp (-(δ / 4) * t) := by
    refine ⟨|C₀| + |C₁| * (1 / (1 - δ / 4)), fun t ht => (h_step_41686 t ht).trans ?_⟩
    have h1 := hC₀ t (by linarith)
    have a1 : C₀ * rexp (-(δ / 2 / 2) * t) ≤ |C₀| * rexp (-(δ / 4) * t) := by
      rw [show δ / 2 / 2 = δ / 4 by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h3 : t * rexp (-t) ≤ 1 / (1 - δ / 4) * rexp (-(δ / 4) * t) := by
      have hm := AuxNs3680.aux_le_lem_5042 (δ := 1 - δ / 4) (t := t) (by linarith)
      have e : rexp (-t) = rexp (-(1 - δ / 4) * t) * rexp (-(δ / 4) * t) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    have a2 : |C₁| * (t * rexp (-t)) ≤ |C₁| * (1 / (1 - δ / 4)) * rexp (-(δ / 4) * t) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    nlinarith [a1, a2, h1]
  obtain ⟨A, hA1, aux_sym_10764⟩ := AuxNs2067.eventually_filter_le_lem_13 h_step_45126 (by linarith) h
  have hshift : ∀ c, ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S c (t + Real.log q) - S c t| ≤ C * rexp (-(δ / 4) * t) := by
    intro c B
    obtain ⟨C, hC⟩ := aux_sym_10764 B
    refine ⟨|C| * Fintype.card Γ + 2 * |C₂|, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t ht aux_sym_799 q hq h_step_290 h_step_40234
    have h_step_7959 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h_step_46294 := fun c' => ht q hq h_step_290 h_step_40234 c'
    have h_step_31253 : rexp (-δ * t) ≤ rexp (-(δ / 4) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h_step_17905 : rexp (-(δ / 4) * (t + Real.log q)) ≤ rexp (-(δ / 4) * t) :=
      Real.exp_le_exp.2 (by nlinarith)
    have aux_sym_9572 := abs_le.1 (hC₂ t aux_sym_799)
    have aux_sym_10464 := abs_le.1 (hC₂ (t + Real.log q) (by linarith))
    have h_step_18821 := Finset.add_sum_erase Finset.univ
      (fun c' => S c' (t + Real.log q) - S c' t) (Finset.mem_univ c)
    have hsum : ∑ c', (S c' (t + Real.log q) - S c' t) =
        (∑ c', S c' (t + Real.log q) - (h_step_2559 - m)) - (∑ c', S c' t - (h_step_2559 - m)) := by
      rw [Finset.sum_sub_distrib]
      ring
    have h_step_12352 : ∑ c' ∈ Finset.univ.erase c, (S c' (t + Real.log q) - S c' t) ≤
        Fintype.card Γ * (|C| * rexp (-δ * t)) := by
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => (h_step_46294 c').trans
              (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
        _ ≤ ∑ _c' : Γ, |C| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have f1 : C₂ * rexp (-(δ / 4) * t) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have f2 : C₂ * rexp (-(δ / 4) * (t + Real.log q)) ≤ |C₂| * rexp (-(δ / 4) * t) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left h_step_17905 (abs_nonneg _))
    have aux_sym_2616 : Fintype.card Γ * (|C| * rexp (-δ * t)) ≤
        |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have := mul_le_mul_of_nonneg_left h_step_31253 (mul_nonneg (abs_nonneg C) hn.le)
      linarith
    have aux_sym_9157 : C * rexp (-δ * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
      have g1 : C * rexp (-δ * t) ≤ |C| * rexp (-(δ / 4) * t) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_left h_step_31253 (abs_nonneg _))
      have g2 : |C| * rexp (-(δ / 4) * t) ≤ |C| * Fintype.card Γ * rexp (-(δ / 4) * t) := by
        have := mul_le_mul_of_nonneg_left hn1 (mul_nonneg (abs_nonneg C) (Real.exp_pos (-(δ / 4) * t)).le)
        linarith
      linarith
    have hc' := h_step_46294 c
    rw [abs_le]
    constructor
    · nlinarith [h_step_18821, hsum, h_step_12352, f1, f2, aux_sym_2616, aux_sym_9572, aux_sym_10464]
    · nlinarith [hc', aux_sym_9157, abs_nonneg C₂, Real.exp_pos (-(δ / 4) * t)]
  have hlim : ∀ c, ∃ ℓ : ℝ, Tendsto (S c) atTop (𝓝 ℓ) := by
    intro c
    obtain ⟨ℓ, _, hℓ, _⟩ := tendsto_eventually_le_of_log_lem (h_step_8232 c) aux_sym_4563 (by linarith : (0 : ℝ) < A)
      (by linarith : (0 : ℝ) < δ / 4) (hshift c)
    exact ⟨ℓ, hℓ⟩
  choose ℓ hℓ using hlim
  have aux_sym_8976 : ∀ c, ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ℓ c - S c t ≤ D * rexp (-δ * t) := by
    intro c
    obtain ⟨B, hB⟩ := aux_sym_4563.eventually_filter_le_lem_120 (by linarith : (0 : ℝ) < A)
    obtain ⟨C, hC⟩ := aux_sym_10764 B
    refine eventually_filter_le_of_tendsto_lem (C := C) hδ (Real.log_pos one_lt_two) (hℓ c) ?_
    filter_upwards [tendsto_exp_atTop.eventually hB, hC, eventually_ge_atTop (1 : ℝ)]
      with t h_step_20935 h_step_43123 aux_sym_799
    obtain ⟨q, hq, h_step_290, h_step_40234⟩ := h_step_20935
    have eA : rexp t ^ A = rexp (A * t) := by rw [← Real.exp_mul, mul_comm]
    have eB : rexp t ^ B = rexp (B * t) := by rw [← Real.exp_mul, mul_comm]
    rw [eA] at h_step_290
    rw [eB] at h_step_40234
    refine ⟨t + Real.log q, ?_, h_step_43123 q hq h_step_290 h_step_40234 c⟩
    have h2 : (2 : ℝ) ≤ q := by
      have := Real.add_one_le_exp (A * t)
      nlinarith
    have := Real.log_le_log (by norm_num) h2
    linarith
  choose D hD using aux_sym_8976
  have h_step_16331 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (∑ c, ℓ c)) :=
    tendsto_finsetSum _ fun c _ => hℓ c
  have h_step_23750 : Tendsto (fun t : ℝ => C₂ * rexp (-(δ / 4) * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(δ / 4) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₂
  have h_step_55598 : Tendsto (fun t => ∑ c, S c t) atTop (𝓝 (h_step_2559 - m)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ h_step_23750
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.dist_eq]
    exact hC₂ t ht
  have h_step_23698 : ∑ c, ℓ c = h_step_2559 - m := tendsto_nhds_unique h_step_16331 h_step_55598
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (Filter.eventually_all.2 hD)
  set AuxStruct54 := ∑ c, |D c| with h_step_21322
  have h_step_17201 : 0 ≤ AuxStruct54 := Finset.sum_nonneg fun c _ => abs_nonneg _
  have hbound : ∀ t ≥ max t₁ 1, |S c t - ℓ c| ≤
      |auxDef_9133 t - h_step_2559| + |C₁| * (t * rexp (-t)) + AuxStruct54 * rexp (-δ * t) := by
    intro t ht
    have aux_sym_799 : t₁ ≤ t := le_trans (le_max_left _ _) ht
    have h_step_46994 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have h_step_3241 := ht₁ t aux_sym_799
    have hab : ∀ c', D c' * rexp (-δ * t) ≤ |D c'| * rexp (-δ * t) := fun c' =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have hle : |D c| * rexp (-δ * t) ≤ AuxStruct54 * rexp (-δ * t) :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun c' _ => abs_nonneg (D c')) (Finset.mem_univ c))
        (Real.exp_pos _).le
    have h_step_18821 := Finset.add_sum_erase Finset.univ (fun c' => S c' t - ℓ c') (Finset.mem_univ c)
    have hsum : ∑ c', (S c' t - ℓ c') = ∑ c', S c' t - (h_step_2559 - m) := by
      rw [Finset.sum_sub_distrib, h_step_23698]
    have h_step_12352 : -(∑ c' ∈ Finset.univ.erase c, (S c' t - ℓ c')) ≤ AuxStruct54 * rexp (-δ * t) := by
      rw [← Finset.sum_neg_distrib]
      calc _ ≤ ∑ c' ∈ Finset.univ.erase c, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum fun c' _ => by linarith [h_step_3241 c', hab c']
        _ ≤ ∑ c' : Γ, |D c'| * rexp (-δ * t) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        _ = AuxStruct54 * rexp (-δ * t) := by rw [h_step_21322, Finset.sum_mul]
    have h_step_31216 := abs_le.1 ((h_step_41686 t h_step_46994).trans le_rfl)
    have hk := abs_nonneg (auxDef_9133 t - h_step_2559)
    have aux_sym_9197 : 0 ≤ |C₁| * (t * rexp (-t)) :=
      mul_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [abs_le]
    constructor
    · linarith [h_step_3241 c, hab c, hle]
    · linarith [h_step_31216.2, h_step_12352, h_step_18821, hsum]
  refine ⟨ℓ c, fun σ hσ => ?_⟩
  have hcont : ContinuousOn (fun t => |S c t - ℓ c| * rexp (σ * t)) (Set.Ici 0) :=
    (((h_step_8232 c).continuousOn.sub continuousOn_const).abs).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hσ1 : 0 < 1 - σ := by linarith
  have hg : IntegrableOn (fun t => |auxDef_9133 t - h_step_2559| * rexp (σ * t) +
      |C₁| * (t * rexp (-((1 - σ) * t))) + AuxStruct54 * rexp (-(δ - σ) * t)) (Set.Ioi 0) :=
    ((h_step_41150 σ hσ).add ((integrable_lem_38 hσ1).const_mul _)).add
      ((exp_neg_integrableOn_Ioi 0 (by linarith : 0 < δ - σ)).const_mul _)
  refine integrable_of_continuous_norm_lem_2 hcont hg (le_trans zero_le_one (le_max_right t₁ 1))
    fun t ht => ?_
  have hb := hbound t ht
  have e1 : t * rexp (-t) * rexp (σ * t) = t * rexp (-((1 - σ) * t)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have e2 : rexp (-δ * t) * rexp (σ * t) = rexp (-(δ - σ) * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos (σ * t)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hpos]
  have := mul_le_mul_of_nonneg_right hb hpos.le
  calc |S c t - ℓ c| * rexp (σ * t) ≤
      (|auxDef_9133 t - h_step_2559| + |C₁| * (t * rexp (-t)) + AuxStruct54 * rexp (-δ * t)) * rexp (σ * t) :=
        this
    _ = _ := by
      rw [add_mul, add_mul, mul_assoc |C₁|, e1, mul_assoc AuxStruct54, e2]

end aux_sym_9833
