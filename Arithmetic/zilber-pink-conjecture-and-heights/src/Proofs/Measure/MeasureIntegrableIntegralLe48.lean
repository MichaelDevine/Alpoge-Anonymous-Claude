module
public import Proofs.Measure.MeasureLogEnnreal
public import Proofs.Measure.MeasurableMeasureIntegrableLe35

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789 MeasureTheory Set
open scoped ENNReal

theorem aux_le_lem_5577 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * aux_sym_3595 B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * aux_sym_3595 B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold aux_sym_3595
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem aux_le_lem_4949 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * aux_sym_3595 B - 4 * B * μ / m - 4 * aux_sym_3595 B * (j + 5)) :
    1 + 8 * aux_sym_3595 B - 4 * B * μ / m - 4 * aux_sym_3595 B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have aux_sym_4104 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : aux_sym_3595 B * (2 * B + 2) = 1 := by
    unfold aux_sym_3595; field_simp
  have he0 : 0 < aux_sym_3595 B := by unfold aux_sym_3595; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * aux_sym_3595 B * j + 12 * aux_sym_3595 B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_4104 he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem aux_lt_lem_354 (B : ℕ) : 0 < aux_sym_3595 B := by
  unfold aux_sym_3595; positivity

theorem aux_eq_lem_1856 (B : ℕ) : auxDef_7040 B = 1 + 8 * aux_sym_3595 B := by
  unfold auxDef_7040 aux_sym_3595
  field_simp
  ring

theorem aux_eq_lem_4509 (B₁ : ℕ) : (aux_sym_10891 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold aux_sym_10891; push_cast; ring

private theorem aux_lt_lem_359 (B₁ : ℕ) : (0 : ℝ) < aux_sym_10891 B₁ := by
  rw [aux_eq_lem_4509]; positivity

theorem integral_log_le_lem_13 {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), nnrealDef_95 m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), nnrealDef_95 m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold nnrealDef_95
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, integral_log_eq_lem_6 hm hμ hB, mul_comm]

theorem integral_log_le_lem_7 {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), nnrealDef_95 m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, integral_log_eq_lem_6 hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), nnrealDef_95 m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold nnrealDef_95
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem aux_le_lem_10663 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * (i + 1 / 2) - aux_sym_3595 B) 0) ^ 2 ≤
        8 * aux_sym_3595 B * aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i ∧
      8 * aux_sym_3595 B * aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i ≤
        (max (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * i) 0) ^ 2 := by
  have aux_sym_4104 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / aux_sym_10891 B₁ := by
    have := aux_lt_lem_359 B₁
    positivity
  have hle : aux_sym_9000 B₁ B μ ≤ auxDef_7040 B := by
    unfold aux_sym_9000
    exact max_le (by linarith) (by unfold auxDef_7040; positivity)
  have hτ : auxDef_7040 B ≤ 7 / 3 := by
    unfold auxDef_7040
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine aux_le_lem_295 hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := aux_lt_lem_354 B; positivity)]
  calc aux_sym_9000 B₁ B μ ≤ auxDef_7040 B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * aux_sym_3595 B) := by
      unfold auxDef_7040 aux_sym_3595
      field_simp
      ring

theorem log_le_lem_22 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem log_le_lem_642 (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
      aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i := by
  have := aux_lt_lem_354 B
  exact mul_nonneg (mul_nonneg (log_le_lem_22 B) (by positivity))
    (aux_le_lem_8776 _ _ _ i)

theorem ennreal_le_lem_12 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    aux_decl_740 (aux_sym_10891 B₁) (j * μ) μ ≤ ENNReal.ofReal (logFinsetSumDef_7 B₁ μ i) := by
  have hm := aux_lt_lem_359 B₁
  rw [integral_finset_eq_lem (aux_eq_lem_4509 B₁) hμ hj, logFinsetSumDef_7,
    ENNReal.ofReal_sum_of_nonneg fun B _ => log_le_lem_642 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (integral_log_le_lem_13 hm hμ (by omega) j
    fun u hu => aux_le_lem_5577 hm hμ B j hu).trans ?_
  have he := aux_lt_lem_354 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / aux_sym_10891 B₁ - 4 * j * aux_sym_3595 B ≤
      aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * (i + 1 / 2) - aux_sym_3595 B := by
    have h1 : auxDef_7040 B - 4 * B * μ / aux_sym_10891 B₁ ≤ aux_sym_9000 B₁ B μ := le_max_left _ _
    rw [aux_eq_lem_1856] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * aux_sym_3595 B)]
  refine mul_le_mul_of_nonneg_left ?_ (log_le_lem_22 B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (aux_le_lem_10663 B₁ aux_sym_4104 hμ i).1

theorem ennreal_le_lem_21 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (logFinsetSumDef_7 B₁ μ i) ≤ aux_decl_740 (aux_sym_10891 B₁) (j * μ) μ := by
  have hm := aux_lt_lem_359 B₁
  rw [integral_finset_eq_lem (aux_eq_lem_4509 B₁) hμ hj, logFinsetSumDef_7,
    ENNReal.ofReal_sum_of_nonneg fun B _ => log_le_lem_642 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := aux_lt_lem_354 B
  refine le_trans ?_ (integral_log_le_lem_7 hm hμ (by omega) j
    (a := max (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * aux_sym_3595 B)]
    exact mul_le_mul_of_nonneg_left (aux_le_lem_10663 B₁ aux_sym_4104 hμ i).2 (log_le_lem_22 B)
  · intro u hu
    rcases le_or_gt (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have aux_sym_8999 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h_step_4359 : 0 < aux_sym_9000 B₁ B μ := by nlinarith
      have hx : 0 < auxDef_7040 B - 4 * B * μ / aux_sym_10891 B₁ := by
        by_contra hc
        push_neg at hc
        have : aux_sym_9000 B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : aux_sym_9000 B₁ B μ = 1 + 8 * aux_sym_3595 B - 4 * B * μ / aux_sym_10891 B₁ := by
        rw [← aux_eq_lem_1856]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := aux_le_lem_4949 hm hμ aux_sym_4104 j hu (by linarith)
      linarith

theorem ennreal_le_lem_23 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    aux_decl_740 (aux_sym_10891 B₁) (i * μ) μ ≤ ENNReal.ofReal (logFinsetSumDef_7 B₁ μ i) :=
  ennreal_le_lem_12 hμ hi (by omega)

theorem ennreal_le_lem_6 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (logFinsetSumDef_7 B₁ μ i) ≤ aux_decl_740 (aux_sym_10891 B₁) (((i : ℝ) - 5) * μ) μ := by
  have := ennreal_le_lem_21 (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end aux_sym_9833.AuxNs38
