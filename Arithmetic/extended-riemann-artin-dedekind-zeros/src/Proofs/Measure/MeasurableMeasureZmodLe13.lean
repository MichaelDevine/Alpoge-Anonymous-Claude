module

public import Proofs.Measure.MeasureFilterExp5
public import Proofs.Polynomial.PolyMatrixDet56
public import Proofs.Measure.MeasureFilterExpLe4
public import Proofs.Measure.MeasureMatrixZmodEq9
public import Proofs.Measure.MeasurableMeasureZmod45
public import Proofs.Measure.MeasurableMeasureZmodLe17
public import Proofs.Measure.MeasureFilterExp9
public import Proofs.Measure.MeasureFilterNnrealLe12
public import Proofs.Measure.MeasureFilterNnrealLe11
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs6427

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem le_of_dist_nnreal_lem_13 {Y X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] [MetricSpace Y] [aux_sym_10020 Y]
    [AuxNs355 Y] (ι : Y → X) (hι : ∀ u v, aux_sym_6129 (ι u) (ι v) = aux_sym_6129 u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ aux_sym_6129 x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : aux_sym_2804 a ≤ M) (hnb : aux_sym_2804 b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ aux_sym_6129 a b := by
  have aux_sym_7635 := aux_le_lem_3977 a b (ι g)
  have aux_sym_4725 := aux_le_lem_3977 (ι g) a (ι (ϖ⁻¹ • x))
  rw [aux_sym_876 (ι g) a, aux_sym_876 (ι g) (ι (ϖ⁻¹ • x)), hι, aux_sym_1725] at aux_sym_4725
  have hng : aux_sym_2804 (ι g) ≤ M + δ := by
    have h1 : aux_sym_2804 (ι g) ≤ dist (ι g) b + aux_sym_2804 b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have h_step_34268 : 0 ≤ aux_sym_2804 a := dist_nonneg
  have h_step_47663 : 0 ≤ aux_sym_2804 (ι g) := dist_nonneg
  have aux_sym_1538 : 0 ≤ dist b (ι g) := dist_nonneg
  have aux_sym_5488 : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have h_step_7314 : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * aux_sym_6129 x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : aux_sym_2804 a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb aux_sym_1538 (h_step_34268.trans hna)
  have e2 : aux_sym_2804 (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha aux_sym_5488 (h_step_47663.trans hng)
  have a1 := (abs_le.mp aux_sym_7635).1
  have a2 := (abs_le.mp aux_sym_4725).1
  linarith

theorem log_nnreal_le_lem_41 (hH : expNnrealDef_4) : ∃ C c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : AuxStruct286, aux_sym_6649 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], AuxNs3837 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AuxNs3805 sc' (Q' i) (Cone.auxDef_5939 sc'.n ((auxDef_568 g i₀ kl aux_sym_2565).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q' α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α),
    ∀ B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q', AuxNs2909 B →
      sc.ω.AuxNs6603 (1 / 2) fun P =>
        5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε / 2) - 1 / 2 ≤ aux_sym_6129 (w.A.auxDef_6224 P ((nnrealDef_97 (κ := κ) ϖ R' K).Y B)) (w.A.auxDef_6224 P ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B)) := by
  obtain ⟨aux_sym_8497, aux_sym_741, ha⟩ := log_nnreal_le_lem_49 hH
  obtain ⟨aux_sym_4629, hj⟩ := AuxNs4717.zmod_dist_le_lem_34
  obtain ⟨aux_sym_8737, cs, hs⟩ := AuxNs4717.zmod_dist_le_lem_2 hH
  obtain ⟨ce, he⟩ := aux_le_lem_389 (aux_sym_8497 + 1) (aux_sym_8497 + 1)
  refine ⟨aux_sym_8497 + aux_sym_8737, aux_sym_741 + aux_sym_4629 + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N aux_sym_6804 ϖ i₀ kl aux_sym_2565 hS R' h_step_17547 h_step_3500 sc' h_step_42058 hω hT hG hn Q' h_step_54612 h_step_43154 h_step_36063 K J' B hB
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_17492 : ∀ c', c' ≤ aux_sym_741 + aux_sym_4629 + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_step_36657 h).trans hS.fld_748
  have h_step_45884 : sc.T ^ (aux_sym_741 + aux_sym_4629 + cs + ce + 10) ≤ g.β := hE.aux_sym_7415.2.2.2.1
  have h_step_7662 : (100 : ℝ) ≤ g.β := le_trans h_step_49552 (le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_45884)
  have h_step_17974 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (aux_sym_741 + aux_sym_4629 + cs + ce + 10) ≤ sc.lo := hE.aux_sym_7415.2.2.2.2.1
  have aux_sym_8343 : AuxNs3837 ((g.β * sc.T) ^ aux_sym_741) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_17974 (by omega))
  have aux_sym_6822 : AuxNs3837 ((g.β * sc.T) ^ cs) Q' := h_step_43154.mono (pow_le_pow_right₀ h_step_17974 (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    R' h_step_17547 h_step_3500 sc' (h_step_42058.mono (by omega)) hω hT hG hn Q' aux_sym_8343 h_step_36063 K J' B hB
  have hmn : m ≤ sc.n := hS.fld_1062.trans hS.r_le_n
  have h_step_22233 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.fld_1062).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ h_step_16016 (h_step_17492 aux_sym_4629 (by omega)) κ m h_step_22233 hS.fld_2473 Q'
    (AuxNs4717.finsetIndicatorSumDef_4 g m i₀ kl aux_sym_2565) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl aux_sym_2565 (hS.mono (by omega) (by omega))
    R' h_step_17547 h_step_3500 sc' (h_step_42058.mono (by omega)) hω hT hG hn Q' aux_sym_6822 h_step_36063 K B hB
  have h_step_4484 := he sc Θ h_step_16016 (h_step_17492 ce (by omega))
  have h_step_262 : aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 5 := aux_le_lem_3757 sc 4
  have h_step_27984 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := by unfold aux_sym_7357.aux_decl_302; positivity
  have h_step_13053 : aux_sym_7357.aux_decl_302 sc 4 ≤ 1 := aux_le_lem_9782 sc 4
  have h_step_2030 : aux_sym_7357.aux_decl_302 sc 4 * Θ ^ aux_sym_8497 + (Θ ^ aux_sym_8497 + aux_sym_7357.aux_decl_302 sc 4) * aux_sym_7357.aux_decl_302 sc 4 ≤ 1 / 2 := by
    have aux_sym_5406 : Θ ^ (aux_sym_8497 + 1) = Θ ^ aux_sym_8497 * Θ := pow_succ Θ aux_sym_8497
    have aux_sym_9176 : 0 ≤ Θ ^ aux_sym_8497 := by positivity
    have aux_sym_9197 : 1 ≤ Θ ^ aux_sym_8497 := one_le_pow₀ h_step_36657
    have h5 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := h_step_27984.trans h_step_262
    have aux_sym_10106 : aux_sym_7357.aux_decl_302 sc 5 * (Θ ^ aux_sym_8497 * Θ) ≤ 1 / 3 := by
      have h := h_step_4484
      rw [aux_sym_5406] at h
      have e : aux_sym_7357.aux_decl_302 sc 5 * (1 + Θ ^ aux_sym_8497 * Θ + 2 * (Θ ^ aux_sym_8497 * Θ)) =
          aux_sym_7357.aux_decl_302 sc 5 + 3 * (aux_sym_7357.aux_decl_302 sc 5 * (Θ ^ aux_sym_8497 * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : aux_sym_7357.aux_decl_302 sc 5 * Θ ^ aux_sym_8497 ≤ 1 / 300 := by
      have h1 : aux_sym_7357.aux_decl_302 sc 5 * Θ ^ aux_sym_8497 * 100 ≤ aux_sym_7357.aux_decl_302 sc 5 * Θ ^ aux_sym_8497 * Θ :=
        mul_le_mul_of_nonneg_left h_step_16016 (by positivity)
      have e2 : aux_sym_7357.aux_decl_302 sc 5 * (Θ ^ aux_sym_8497 * Θ) = aux_sym_7357.aux_decl_302 sc 5 * Θ ^ aux_sym_8497 * Θ := by ring
      linarith
    have h_step_21241 : aux_sym_7357.aux_decl_302 sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 aux_sym_9197
      linarith
    have h_step_256 : aux_sym_7357.aux_decl_302 sc 4 * Θ ^ aux_sym_8497 ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right h_step_262 aux_sym_9176) h7
    have h_step_42554 : aux_sym_7357.aux_decl_302 sc 4 ≤ 1 / 300 := h_step_262.trans h_step_21241
    have h_step_11541 : aux_sym_7357.aux_decl_302 sc 4 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 4 * 1 := mul_le_mul_of_nonneg_left h_step_13053 h_step_27984
    have aux_sym_7858 : aux_sym_7357.aux_decl_302 sc 4 * Θ ^ aux_sym_8497 + (Θ ^ aux_sym_8497 + aux_sym_7357.aux_decl_302 sc 4) * aux_sym_7357.aux_decl_302 sc 4 =
        2 * (aux_sym_7357.aux_decl_302 sc 4 * Θ ^ aux_sym_8497) + aux_sym_7357.aux_decl_302 sc 4 * aux_sym_7357.aux_decl_302 sc 4 := by ring
    linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one aux_sym_4786]
      linarith [sc.aux_sym_2272, (div_le_one aux_sym_4786).mpr aux_sym_9572, show 1 / sc.T ≤ 1 from (div_le_one aux_sym_4786).mpr aux_sym_9572]
    exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) he)
  have aux_sym_7601 : Θ ≤ sc.T := by simpa using h_step_17492 1 (by omega)
  have h_step_24264 : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right h_step_7662 aux_sym_4786.le
  have h_step_50370 : 100 ≤ g.β * sc.T := by linarith
  have h_step_12965 : sc.T ≤ g.β * sc.T := by linarith
  have h_step_36733 : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have h_step_48525 : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left h_step_48525 (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (aux_sym_741 + aux_sym_4629 + cs + ce + 10) := pow_le_pow_right₀ h_step_17974 (by omega)
    linarith
  have h_step_25833 := g.fld_2681
  have hε0 := hS.ε_pos
  have aux_sym_989 := g.fld_2271
  have h_step_30863 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have h_step_34010 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_step_47700 : (0 : ℝ) < ϖ := by rw [hS.exp_fld_16]; positivity
  have h_step_50781 : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.exp_fld_16]; ring
  have h_step_21305 : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [h_step_50781]
      have := le_mul_of_one_le_right aux_sym_989.le h_step_34010
      linarith
    exact_mod_cast this
  have h_step_22961 : 2 ≤ Real.exp (aux_sym_2565 * g.η) := by
    have h1 : Real.log 2 / g.η ≤ aux_sym_2565 := by rw [hS.log_fld_28]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ aux_sym_2565 * g.η := by rwa [div_le_iff₀ h_step_25833] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have aux_sym_8910 : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.aux_sym_9750]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ h_step_25833] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have h_step_6448 : Real.exp (((i₀ + aux_sym_2565 : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (aux_sym_2565 * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have h_step_22334 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.aux_sym_6709]; ring_nf
  have aux_sym_10764 : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + aux_sym_2565 : ℕ) : ℝ) * g.η) := by
    rw [h_step_50781, h_step_6448]
    have h := mul_le_mul_of_nonneg_left h_step_22961 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (aux_sym_2565 * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (aux_sym_2565 * g.η)) := by ring
  have h_step_7145 : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [h_step_50781, h_step_22334]
    have h := mul_le_mul_of_nonneg_left aux_sym_8910 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ auxDef_568 g i₀ kl aux_sym_2565 := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h_step_7145 h1, h2.trans aux_sym_10764⟩
  have h_step_44527 : g.β * Real.exp (((i₀ + aux_sym_2565 : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + aux_sym_2565 : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.fld_750) h_step_25833.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.aux_sym_7415.2.2.1) aux_sym_989.le
  have h_step_50150 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right aux_sym_989.le h
    linarith
  have hmeas : MeasurableSet (auxDef_568 g i₀ kl aux_sym_2565) := by unfold auxDef_568; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ AuxNs4717.finsetIndicatorSumDef_4 g m i₀ kl aux_sym_2565 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine AuxNs4717.le_of_exp_lem_21 g ⟨?_, h2.trans aux_sym_10764⟩ hij
    rw [h_step_50781] at h1
    linarith
  have h_step_50089 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ AuxNs4717.finsetIndicatorSumDef_4 g m i₀ kl aux_sym_2565 i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine AuxNs4717.le_of_exp_lem_34 g ⟨lt_of_le_of_lt h_step_7145 h1, ?_⟩ hj
    rw [h_step_50781] at h2
    linarith
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, h_step_48230⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P hP
  obtain ⟨h_step_10751, h_step_43370⟩ := sc.aux_sym_7862 P hP
  have h_step_344 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_step_10751
  have h_step_44034 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h_step_42180 : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.fld_1960
    linarith
  have h_step_41930 : auxDef_568 g i₀ kl aux_sym_2565 ⊆ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) := by
    rw [w.aux_sym_545.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have h_step_18664 : ∀ α : AuxStruct196 κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : AuxStruct196 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_43370 _
    linarith
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 (q := fun α : AuxStruct196 κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.aux_sym_3445]) (h_step_18664 α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have h_step_29080 : AuxNs1163 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_step_50981, fun α => (h_step_42209 α).trans ?_⟩
    rw [div_le_iff₀ (h_step_18664 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.aux_sym_3445.le (h_step_18664 α).le
    linarith
  have h_step_18853 : AuxNs2909 (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    aux_sym_1069.aux_lem_17925 h_step_29080.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) h_step_29080
  have hxj := h_step_48230 h7 (fun o k i => E (k, i) o) h_step_29080
  obtain ⟨hfix, hx'⟩ := AuxNs4717.of_zmod_nnreal_lem_59 (w.sys P h7) w.aux_sym_545 h7 h_step_44034 sc.aux_sym_1418 hmn h_step_18853 h_step_21305 hmeas h_step_41930
  have h_step_17940 := finset_le_of_measurable_zmod_lem (w.sys P h7) w.aux_sym_545 h7 h_step_44034 sc.aux_sym_1418 hmn h_step_18853 (ε := ε / 2) (by linarith)
    (by linarith [hS.aux_sym_4997]) h_step_42180 h_step_21305 hmeas hsub h_step_41930 (AuxNs4717.aux_lem_27451 g hmn i₀ kl aux_sym_2565)
    (AuxNs4717.aux_sym_4139 g m i₀ kl aux_sym_2565) hhi h_step_50089 hfix hx'
  have hna : aux_sym_2804 (w.A.auxDef_6224 P ((nnrealDef_97 (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ aux_sym_8497 := by rw [aux_sym_279.aux_eq_lem_7953]; exact hnx
  have hnb : aux_sym_2804 (w.A.auxDef_6224 P ((AuxStruct302.aux_decl_151 fun α => (J' α).toAuxStruct96.toAuxStruct302).Y B)) ≤ Θ ^ aux_sym_8497 := by
    rw [aux_sym_279.aux_eq_lem_7953]; exact hny
  have hfin := le_of_dist_nnreal_lem_13 (w.core P).aux_decl_62 (fun u v => ((w.core P).aux_eq_lem_14581 u v).1) h_step_47700
    (L := 5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε / 2)) (by
      refine le_of_eq_of_le ?_ h_step_17940
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε / 2) - 1 / 2
      ≤ 5 * κ * (aux_sym_7106 m : ℝ) * (aux_sym_9676 - ε / 2) -
          (aux_sym_7357.aux_decl_302 sc 4 * Θ ^ aux_sym_8497 + (Θ ^ aux_sym_8497 + aux_sym_7357.aux_decl_302 sc 4) * aux_sym_7357.aux_decl_302 sc 4) := by linarith [h_step_2030]
    _ ≤ _ := hfin

end aux_sym_10207.Filter.AuxNs6427
