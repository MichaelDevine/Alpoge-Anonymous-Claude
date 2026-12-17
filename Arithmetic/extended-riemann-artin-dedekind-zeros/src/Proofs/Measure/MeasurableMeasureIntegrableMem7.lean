module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureZmodDistLe36

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs386

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

private theorem exp_mem_lem_21 {A : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AuxNs149 m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (aux_sym_8036 : A.aux_sym_3831 h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply aux_sym_8036
    simp only [aux_sym_2427.aux_sym_3831, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have aux_sym_514 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have aux_sym_6142 : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have aux_sym_6640 : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at aux_sym_6142 aux_sym_6640
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have aux_sym_5417 : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [aux_sym_5417, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have aux_sym_8602 : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ aux_sym_8602
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ aux_sym_8602] at h1; linarith
  · rw [div_le_iff₀ aux_sym_8602] at h2; linarith

private theorem measurable_lem_122 (A : aux_sym_2427) (h η : ℝ) (j : ℕ) : Measurable (A.aux_sym_3831 h η j) := by
  unfold aux_sym_2427.aux_sym_3831
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem aux_eq_lem_349 (A : aux_sym_2427) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.aux_sym_3831 h η j μ = A j (-1) := by
  unfold aux_sym_2427.aux_sym_3831
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem aux_le_lem_10245 {A B : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AuxNs149 m k₀ k₁) (hB : B.AuxNs149 m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ aux_sym_7357.nnrealDef_188 n (A.aux_sym_3831 h η) (B.aux_sym_3831 h η) := by
  have h_step_22516 : ∀ (C : aux_sym_2427), C.AuxNs149 m k₀ k₁ → ∀ j μ, (C.aux_sym_3831 h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.aux_sym_3831 h η j μ : ℝ) * B.aux_sym_3831 h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.aux_sym_3831 h η j μ : ℝ) * A.aux_sym_3831 h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.aux_sym_3831 h η j μ : ℝ) * B.aux_sym_3831 h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : aux_sym_2427, ∫ μ in Set.Ioi (0 : ℝ), (C.aux_sym_3831 h η j μ : ℝ) * D.aux_sym_3831 h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [aux_eq_lem_349 C hz j μ hμ, aux_eq_lem_349 D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set aux_sym_3389 : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with aux_sym_989
      have h_step_42756 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : aux_sym_2427, C.AuxNs149 m k₀ k₁ → D.AuxNs149 m k₀ k₁ →
          IntegrableOn (fun μ => (C.aux_sym_3831 h η j μ : ℝ) * D.aux_sym_3831 h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 aux_sym_3389).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((measurable_lem_122 C h η j).coe_nnreal_real).mul
            ((measurable_lem_122 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.aux_sym_3831 h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_step_42756.le) μ
          · have hmem := exp_mem_lem_21 hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have aux_sym_7077 : (0 : ℝ) ≤ C.aux_sym_3831 h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.aux_sym_3831 h η j μ := NNReal.coe_nonneg _
            have hc1 := h_step_22516 C hC j μ
            have aux_sym_1538 := h_step_22516 D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg aux_sym_7077 hdn) hμ'.le)]
            calc (C.aux_sym_3831 h η j μ : ℝ) * D.aux_sym_3831 h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le h_step_42756 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.aux_sym_3831 h η j μ : ℝ) * A.aux_sym_3831 h η j μ / μ + (B.aux_sym_3831 h η j μ : ℝ) * B.aux_sym_3831 h η j μ / μ -
          2 * ((A.aux_sym_3831 h η j μ : ℝ) * B.aux_sym_3831 h η j μ / μ) =
          ((A.aux_sym_3831 h η j μ : ℝ) - B.aux_sym_3831 h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.aux_sym_3831 h η j μ : ℝ) - B.aux_sym_3831 h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold aux_sym_7357.nnrealDef_188 integralNnrealFinsetDef
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def nnrealDef_160 (A B : aux_sym_2427) : aux_sym_2427 := (1 / 2 : ℝ≥0) • (A + B)

private theorem aux_lem_16541 {A B : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.AuxNs149 m k₀ k₁) (hB : B.AuxNs149 m k₀ k₁) :
    (nnrealDef_160 A B).AuxNs149 m k₀ k₁ := by
  obtain ⟨hA1, hA2, aux_sym_5044, aux_sym_9466⟩ := hA
  obtain ⟨hB1, aux_sym_4104, aux_sym_8842, aux_sym_5852⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · intro i j hij
    simp only [nnrealDef_160, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [nnrealDef_160, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := aux_sym_4104 j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [nnrealDef_160, aux_sym_5044 j k hj, aux_sym_8842 j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply aux_sym_8036
        simp [nnrealDef_160, ha, hb]
      exact aux_sym_5852 j k hb
    · exact aux_sym_9466 j k ha

private theorem nnreal_eq_lem_65 (A B : aux_sym_2427) (h η : ℝ) :
    (nnrealDef_160 A B).aux_sym_3831 h η = (1 / 2 : ℝ≥0) • (A.aux_sym_3831 h η + B.aux_sym_3831 h η) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_160, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem aux_lem_4358 {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (h_step_51167 : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have h_step_8625 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]; exact he
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ aux_sym_9572
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le aux_sym_1386 h_step_53901) (le_max_right _ _)
  have h_step_54353 : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr h_step_54353).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log h_step_54353 (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one h_step_54353.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr h_step_54353
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_step_43164 : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) h_step_54353.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at h_step_43164; linarith
        · rw [max_eq_left hm] at h_step_43164; linarith

private theorem sqrt_le_lem_72 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) :
    Real.sqrt (2 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, aux_sym_7357.aux_decl_302]; positivity
  have h_step_31538 : aux_sym_7357.aux_decl_302 sc 2 ≤ u := by
    rw [hu, o₁, aux_sym_7357.aux_decl_302, aux_sym_7357.aux_decl_302]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_41701 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by rw [aux_sym_7357.aux_decl_302]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) aux_sym_4786.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg aux_sym_4786.le, hu, o₁, aux_sym_7357.aux_decl_302, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt aux_sym_4786.le).symm
  have h_step_44630 : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : aux_sym_7357.aux_decl_302 sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_step_41701 h_step_31538 2
  calc Real.sqrt (2 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrt_card_le_lem_4 {σ : Type} [Fintype σ] {d : σ → ℝ} {aux_sym_4684 κ : ℝ} (hd : ∀ α, 0 ≤ d α) (h_step_12493 : 0 ≤ aux_sym_4684)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * aux_sym_4684 ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (aux_sym_4684 + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with h_step_20107
  have aux_sym_7333 : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [h_step_20107] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have h_step_39682 : ∑ α, Real.sqrt (d α) ≤ M * aux_sym_4684 := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * aux_sym_4684) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * aux_sym_4684 ^ 2) := mul_le_mul_of_nonneg_left hs aux_sym_7333
        _ = (M * aux_sym_4684) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg aux_sym_7333 h_step_12493]
  have aux_sym_4200 : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, h_step_20107]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((aux_sym_4684 + κ) * Real.sqrt M) ^ 2 := by
    rw [aux_sym_4200, mul_pow, Real.sq_sqrt aux_sym_7333]
    nlinarith [mul_le_mul_of_nonneg_left h_step_39682 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((aux_sym_4684 + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (aux_sym_4684 + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg h_step_12493 hκ) (Real.sqrt_nonneg _))

theorem log_card_le_lem_5 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (P' : σ → aux_sym_2427) (aux_sym_4684 : ℝ),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ aux_sym_4684 → (∀ α, (P' α).AuxNs149 m k₀ k₁) →
    ∑ α, aux_sym_7357.nnrealDef_188 sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P' α) ≤ Fintype.card σ * aux_sym_4684 ^ 2 →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η P' q D R o (ε + aux_sym_4684 + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 P' aux_sym_4684 hT _ hSup hP aux_sym_1439 _ _ _ _ _ _ _ h_step_51167 h_step_54627 _ _
    hUT h_step_12493 hP' hsum s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := h_step_54627
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hcell : ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc (q α) ((P' α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (aux_sym_1439 α) (by linarith [h_step_51167 α])
  choose ζ' hζ' using hcell
  have h_step_42453 : ∀ α, aux_sym_7087 (s.ζ α).toAuxStruct302 (ζ' α).toAuxStruct302
      (Real.sqrt (aux_sym_7357.nnrealDef_188 sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P' α)) +
        Real.sqrt (2 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, h_step_17208, hQq, h_step_46474, h_step_7095⟩ :=
      aux_lem_4358 (NeZero.ne (q α)) hT.1 hlo (h_step_51167 α)
    have : NeZero Q := ⟨h_step_17208⟩
    have h_step_52452 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (nnrealDef_160 (P α) (P' α)) (aux_lem_16541 (hP α) (hP' α))
    rw [nnreal_eq_lem_65] at hM
    obtain ⟨aux_sym_2264⟩ := (hSup (P α) (hP α)).1 Q h_step_46474 h_step_52452
    obtain ⟨aux_sym_10635⟩ := (hSup (P' α) (hP' α)).1 Q h_step_46474 h_step_52452
    obtain ⟨aux_sym_5531⟩ := hM.1 Q h_step_46474 h_step_52452
    obtain ⟨h_step_49150, h_step_6966⟩ := hM.2 (q α) (aux_sym_1439 α) (by linarith [h_step_51167 α])
    exact aux_sym_7357.dist_le_of_zmod_log_lem_15 hQq h_step_49029 hT aux_sym_2264 aux_sym_10635 aux_sym_5531 h_step_6966 (s.good α) (hζ' α) hX
  have hpi := aux_sym_7087.aux_decl_151 (F := fun α => (s.ζ α).toAuxStruct302) (F' := fun α => (ζ' α).toAuxStruct302) h_step_42453
  have hd : ∀ α, 0 ≤ aux_sym_7357.nnrealDef_188 sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P' α) := fun α =>
    aux_le_lem_10245 (hP α) (hP' α) h η sc.n
  have h_step_18868 : 0 ≤ Real.sqrt (2 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrt_card_le_lem_4 hd h_step_12493 h_step_18868 hsum
  have hκ := sqrt_le_lem_72 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, aux_sym_3679 := ?_ }, rfl⟩
  intro X hX
  have h1 := s.aux_sym_3679 X hX
  have h2 := hpi X hX
  have aux_sym_7333 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X)
      ≤ dist (s.y.Y X) ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X) +
        dist ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (aux_sym_4684 + Real.sqrt (2 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + aux_sym_4684 + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end aux_sym_10207.AuxNs200.AuxNs386
