module

public import Proofs.Measure.MeasureExpLog5
public import Proofs.Measure.MeasureZmodNnreal17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureIntegrableNs10

theorem exp_log_iff_lem_3 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    ⌈Real.log (μ / h) / η⌉ - 1 = k ↔
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) := by
  have h_step_27654 : 0 < μ / h := div_pos hμ hh
  rw [sub_eq_iff_eq_add, Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h_step_48525 : (k : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).1 (by linarith)
      have h3 := (Real.lt_log_iff_exp_lt h_step_27654).1 h_step_48525
      rw [lt_div_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (k * η))]
    · have h2' : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := (div_le_iff₀ hη).1 h2
      have h3 := (Real.log_le_iff_le_exp h_step_27654).1 h2'
      rw [div_le_iff₀ hh] at h3
      linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : Real.exp (k * η) < μ / h := by
        rw [lt_div_iff₀ hh]; linarith [mul_comm h (Real.exp (k * η))]
      have h4 := (lt_div_iff₀ hη).2 ((Real.lt_log_iff_exp_lt h_step_27654).2 h3)
      linarith
    · have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
        rw [div_le_iff₀ hh]; linarith [mul_comm h (Real.exp (((k : ℝ) + 1) * η))]
      exact (div_le_iff₀ hη).2 ((Real.log_le_iff_le_exp h_step_27654).2 h3)

theorem integral_sum_eq_of_log_lem {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (F : ℤ → ℝ) (S : Finset ℤ)
    (hF : ∀ k, k ∉ S → F k = 0) (G : ℝ → ℝ)
    (hG : ∀ μ, 0 < μ → G μ = F (⌈Real.log (μ / h) / η⌉ - 1) / μ) :
    ∫ μ in Set.Ioi (0 : ℝ), G μ = η * ∑ k ∈ S, F k := by
  have ha : ∀ k : ℤ, 0 < h * Real.exp (k * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hb : ∀ k : ℤ, 0 < h * Real.exp ((k + 1) * η) := fun k => mul_pos hh (Real.exp_pos _)
  have hab : ∀ k : ℤ, h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) := fun k =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le
  have key : Set.EqOn G (fun μ => ∑ k ∈ S,
      (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun μ => F k * μ⁻¹) μ)
      (Set.Ioi 0) := by
    intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply]
    rw [hG μ hμ']
    have hc : ∀ k ∈ S, (if μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))
        then F k * μ⁻¹ else 0) = if ⌈Real.log (μ / h) / η⌉ - 1 = k then F k * μ⁻¹ else 0 := by
      intro k _
      simp only [exp_log_iff_lem_3 hh hη hμ' k]
    rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq]
    split_ifs with hmem
    · rw [div_eq_mul_inv]
    · rw [hF _ hmem, zero_div]
  rw [setIntegral_congr_fun measurableSet_Ioi key, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) =
        Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha k).le))
    rw [hsub, ← intervalIntegral.integral_of_le (hab k), intervalIntegral.integral_const_mul,
      integral_inv_of_pos (ha k) (hb k)]
    have hq : h * Real.exp ((k + 1) * η) / (h * Real.exp (k * η)) = Real.exp η := by
      rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hq, Real.log_exp, mul_comm]
  · intro k _
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      ne_of_gt (lt_of_lt_of_le (ha k) hx.1))

theorem finset_sum_eq_lem_46 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (n : ℕ) (P : aux_sym_2427) (S : Finset ℤ)
    (hS : ∀ j k, k ∉ S → P j k = 0) :
    integralNnrealFinsetDef n (P.aux_sym_3831 h η) (P.aux_sym_3831 h η) = η * ∑ j ∈ Finset.range n, ∑ k ∈ S, (P j k : ℝ) ^ 2 := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine integral_sum_eq_of_log_lem hh hη (fun k => (P j k : ℝ) ^ 2) S (fun k hk => by simp [hS j k hk]) _ ?_
  intro μ hμ
  simp only [aux_sym_2427.aux_sym_3831, hμ, ↓reduceIte, sq]

theorem finset_sum_lt_lem_11 {m F : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range m, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = F := by
  have h1 : ∀ j, (((if j < F then 1 else 0 : ℝ≥0)) : ℝ) = if j < F then 1 else 0 := fun j => by
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.range m).filter (fun j => j < F) = Finset.range F := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, Finset.card_range]

theorem finset_sum_le_lem_4 {n F m : ℕ} (hF : F ≤ m) :
    ∑ j ∈ Finset.range n, (if j < F then (1 : ℝ) else 0) ≤ m := by
  rw [Finset.sum_boole]
  have h1 : ((Finset.range n).filter (fun j => j < F)).card ≤ F := by
    calc ((Finset.range n).filter (fun j => j < F)).card ≤ (Finset.range F).card :=
          Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            exact hj.2
      _ = F := Finset.card_range F
  exact_mod_cast h1.trans hF

theorem exp_finset_mem_lem_5 {η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} (F : ℤ → ℕ) (hF : ∀ k, F k ≤ m) :
    (aux_sym_2427.aux_decl_583 F).wt η m k₀ k₁ =
      ∑ k ∈ Finset.Ico k₀ k₁, (F k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  unfold aux_sym_2427.wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← finset_sum_lt_lem_11 (hF k)]
  rfl

variable {σ Pl h_step_43816 : Type}

theorem lt_of_nnreal_lem_9 (e : aux_sym_6449 Pl h_step_43816 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : nnrealDef_75 e h η lam A f (e.up π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        auxDef_10359 A f (e.up π) j k - aux_sym_6449.aux_decl_26 h η lam k else auxDef_10359 A f (e.up π) j k := by
  show nnrealDef_75 e h η lam A f (e (Sum.inl (π, 0))) j k = _
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem lt_of_nnreal_lem_4 (e : aux_sym_6449 Pl h_step_43816 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (π : Pl) (j : ℕ)
    (k : ℤ) : nnrealDef_75 e h η lam A f (e.lo π) j k =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        auxDef_10359 A f (e.lo π) j k + aux_sym_6449.aux_decl_26 h η lam k else auxDef_10359 A f (e.lo π) j k := by
  show nnrealDef_75 e h η lam A f (e (Sum.inl (π, 1))) j k = _
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46, Equiv.symm_apply_apply]
  by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
  · rw [if_pos hc, if_pos hc]
    try rfl
  · rw [if_neg hc, if_neg hc]
    try rfl

theorem eq_of_nnreal_lem_377 (e : aux_sym_6449 Pl h_step_43816 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (α : σ)
    (hα : ∀ p, e (Sum.inl p) ≠ α) (j : ℕ) (k : ℤ) :
    nnrealDef_75 e h η lam A f α j k = auxDef_10359 A f α j k := by
  simp only [nnrealDef_75, aux_sym_6449.nnrealDef_46]
  rcases hs : e.symm α with p | i
  · exact absurd (show e (Sum.inl p) = α by rw [← hs, Equiv.apply_symm_apply]) (hα p)
  · rfl

theorem le_of_exp_lem_41 {lam η h A φ aux_sym_5432 aux_sym_10280 : ℝ} (hη : 0 < η) (hh : 0 < h) (h_step_37854 : 0 ≤ A) (hA1 : A ≤ 1)
    (h_step_1004 : 0 ≤ φ) (hlφ : lam * φ = h * aux_sym_10280) (aux_sym_4735 : aux_sym_10280 ≤ 19 / 10) (h_step_4308 : 0 < aux_sym_5432)
    (h_step_14864 : aux_sym_10280 = aux_sym_5432 * Real.exp η) (h_step_10906 : aux_sym_5432 = aux_sym_10280 * Real.exp (-η)) :
    lam * η * (2 * A * φ - 2 * φ ^ 2) / 2 ≤ A * h * (aux_sym_10280 - aux_sym_5432) + h * η * (19 / 10 * η) := by
  have h_step_11928 : 0 < aux_sym_10280 := by rw [h_step_14864]; exact mul_pos h_step_4308 (Real.exp_pos η)
  have hx1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp η) h_step_4308.le
  have hx2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) h_step_11928.le
  rw [← h_step_14864] at hx1
  rw [← h_step_10906] at hx2
  have h_step_16249 : η * aux_sym_10280 ≤ (1 + η) * (aux_sym_10280 - aux_sym_5432) := by nlinarith
  have h_step_24098 : aux_sym_10280 - aux_sym_5432 ≤ η * aux_sym_10280 := by nlinarith
  have h_step_36501 : 0 ≤ aux_sym_10280 - aux_sym_5432 := by nlinarith [mul_pos h_step_4308 hη]
  have h_step_17840 : 0 ≤ A * h := mul_nonneg h_step_37854 hh.le
  have h_step_20048 : 0 ≤ h * η := (mul_pos hh hη).le
  have h_step_30781 : A * (aux_sym_10280 - aux_sym_5432) ≤ 1 * (η * aux_sym_10280) := mul_le_mul hA1 h_step_24098 h_step_36501 zero_le_one
  have aux_sym_5024 : η * A * (lam * φ) - η * φ * (lam * φ) ≤ η * A * (h * aux_sym_10280) := by
    rw [hlφ]
    nlinarith [mul_nonneg (mul_nonneg hη.le h_step_1004) (mul_nonneg hh.le h_step_11928.le)]
  calc lam * η * (2 * A * φ - 2 * φ ^ 2) / 2
      = η * A * (lam * φ) - η * φ * (lam * φ) := by ring
    _ ≤ η * A * (h * aux_sym_10280) := aux_sym_5024
    _ = A * h * (η * aux_sym_10280) := by ring
    _ ≤ A * h * ((1 + η) * (aux_sym_10280 - aux_sym_5432)) := mul_le_mul_of_nonneg_left h_step_16249 h_step_17840
    _ ≤ A * h * (aux_sym_10280 - aux_sym_5432) + h * η * (19 / 10 * η) := by
        nlinarith [mul_le_mul_of_nonneg_left h_step_30781 h_step_20048,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_4735 hη.le) h_step_20048]

theorem aux_le_lem_7453 {A φ : ℝ} (hA : 1 / 2 ≤ A) (h_step_1004 : 0 ≤ φ) (h_step_10770 : φ ≤ 1 / 8) :
    2 * A * φ - 2 * φ ^ 2 ≤ 7 / 16 * A ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h_step_10770) (by linarith : (0 : ℝ) ≤ 3 / 8 - φ),
    mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 h_step_10770), sq_nonneg (A - 1 / 2)]

theorem aux_le_lem_10118 {A φ : ℝ} (h_step_1004 : 0 ≤ φ) (hφA : φ ≤ A) : 0 ≤ 2 * A * φ - 2 * φ ^ 2 := by
  nlinarith [mul_nonneg h_step_1004 (sub_nonneg.2 hφA)]

theorem aux_le_lem_850 {η Q s m c : ℝ} (hη : 0 ≤ η) (hQ : Q ≤ c * (s * m)) (hs : s * η ≤ 9 / 10) (hm : 0 ≤ m)
    (hc : 0 ≤ c) : η * Q ≤ m * c := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hη, mul_le_mul_of_nonneg_right hs (mul_nonneg hm hc),
    mul_nonneg hm hc]

theorem aux_le_lem_9780 {h η s p c : ℝ} (h_step_20048 : 0 ≤ h * η) (hs : s * η ≤ 9 / 10) (hp0 : 0 ≤ p) (hpc : p ≤ c) :
    p * (s * (h * η * (19 / 10 * η))) ≤ 2 * h * η * c := by
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 h_step_20048), mul_le_mul_of_nonneg_left hpc h_step_20048,
    mul_nonneg h_step_20048 (hp0.trans hpc)]

theorem sqrt_le_lem_87 {η Q Q' : ℝ} (hη : 0 ≤ η) (h_step_2166 : 9 / 16 * Q ≤ Q') :
    3 / 4 * Real.sqrt (η * Q) ≤ Real.sqrt (η * Q') := by
  calc 3 / 4 * Real.sqrt (η * Q) = Real.sqrt (9 / 16 * (η * Q)) := by
        rw [Real.sqrt_mul (show (0 : ℝ) ≤ 9 / 16 by norm_num) (η * Q), show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (η * Q') := Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left h_step_2166 hη])


end MeasureIntegrableNs10

end aux_sym_10207.aux_sym_5838.AuxNs5434
