module
public import Proofs.NumberField.NumberFieldPlaceValuationEqZero2
public import Proofs.NumberField.NumberFieldPlaceIdealEqZero
public import Proofs.NumberField.NumberFieldPlaceFinrankLe70

@[expose] public section

namespace AuxNs599

open NumberField IsDedekindDomain Real Module aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private theorem aux_ne_lem_177 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v aux_sym_6589 h
    have h_step_26621 : aux_sym_7900 v x ≠ 0 := (aux_iff_lem_1383 v hx).mpr aux_sym_6589
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [place_ideal_eq_lem_6 v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr h_step_26621) h

private theorem ideal_log_le_lem_6 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem aux_lem_1908 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (aux_sym_10106 : 6 ∣ n)
    (h_step_48919 : (n : 𝓞 F) ∉ v.asIdeal) : aux_sym_7900 v (1728 : F) = 0 := by
  have h := aux_eq_zero_lem_673 v h_step_48919 (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd aux_sym_10106 6))
  exact_mod_cast h

private theorem aux_eq_lem_6599 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (aux_sym_10106 : 6 ∣ n)
    (h_step_48919 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    aux_sym_7900 v (j / 1728) = aux_sym_7900 v j := by
  have h := aux_eq_lem_4329 v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), aux_lem_1908 aux_sym_10106 h_step_48919, zero_add, eq_comm] at h

private theorem aux_eq_lem_1909 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (aux_sym_10106 : 6 ∣ n)
    (h_step_48919 : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    aux_sym_7900 v (j / 1728 - 1) = aux_sym_7900 v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := aux_eq_lem_4329 v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [aux_lem_1908 aux_sym_10106 h_step_48919, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem aux_le_lem_3348 {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem ideal_log_le_lem_10 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (aux_sym_10106 : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (aux_sym_6589 : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (aux_sym_7900 v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (auxDef_13828 n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (auxDef_4839 n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (aux_sym_7900 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (aux_sym_7900 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-aux_sym_7900 v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := ideal_log_le_lem_6 v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := auxDef_13828 n j)
    (fun w _ => ideal_log_le_lem_6 (F := F) w) v
  have hP := Set.indicator_nonneg (s := auxDef_4839 n M j)
    (fun w _ => ideal_log_le_lem_6 (F := F) w) v
  have aux_sym_1930 := h0 (aux_sym_7900 v (n : F))
  have ha0 := h0 (aux_sym_7900 v (j / 1728))
  have aux_sym_989 := h0 (aux_sym_7900 v (j / 1728 - 1))
  have hc0 := h0 (-aux_sym_7900 v (j / 1728))
  have aux_sym_8664 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) aux_sym_989
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases h_step_48919 : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := aux_le_lem_2333 v hn h_step_48919
    have h2 : L ≤ ((max (aux_sym_7900 v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ aux_sym_7900 v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have h_step_6138 := aux_eq_lem_6599 aux_sym_10106 h_step_48919 hj0
  have h_step_13812 := aux_eq_lem_1909 aux_sym_10106 h_step_48919 hj1
  have hab : aux_sym_7900 v (j / 1728) ≠ 0 ∨ aux_sym_7900 v (j / 1728 - 1) ≠ 0 := by
    rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589
    · exact Or.inl ((aux_iff_lem_1383 v hx0).mpr aux_sym_6589)
    · exact Or.inr ((aux_iff_lem_1383 v hx1).mpr aux_sym_6589)
  rcases lt_trichotomy (aux_sym_7900 v (j / 1728)) 0 with ha | ha | ha
  · by_cases aux_sym_4595 : -aux_sym_7900 v (j / 1728) < M
    · have hmem : v ∈ auxDef_4839 n M j := ⟨h_step_48919, by rw [← h_step_6138]; omega, by rw [← h_step_6138]; exact aux_sym_4595⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-aux_sym_7900 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply aux_le_lem_3348 hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -aux_sym_7900 v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < aux_sym_7900 v (j / 1728 - 1) :=
      lt_of_le_of_ne (aux_le_lem_8710 v ha.ge) (Ne.symm hb)
    by_cases hb2' : aux_sym_7900 v (j / 1728 - 1) = 1
    · have hmem : v ∈ auxDef_13828 n j := ⟨h_step_48919, Or.inr (Or.inr (by rw [← h_step_13812]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (aux_sym_7900 v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply aux_le_lem_3348 (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ aux_sym_7900 v (j / 1728 - 1))
      linarith
  · by_cases aux_sym_2090 : aux_sym_7900 v (j / 1728) ≤ 2
    · have hmem : v ∈ auxDef_13828 n j := by
        refine ⟨h_step_48919, ?_⟩
        rw [← h_step_6138]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (aux_sym_7900 v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply aux_le_lem_3348 (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ aux_sym_7900 v (j / 1728))
      linarith

theorem log_le_lem_331 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (aux_sym_10106 : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    finrankIdealLogDef_6 (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + auxDef_3661 (auxDef_13828 n j) +
      auxDef_3661 (auxDef_4839 n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((aux_ne_lem_177 hx0).union (aux_ne_lem_177 hx1)).subset
      fun v aux_sym_6589 => aux_sym_6589
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have h_step_13447 : finrankIdealLogDef_6 x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold finrankIdealLogDef_6
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have h_step_39268 : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      auxDef_3661 E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold auxDef_3661
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have h_step_39188 : auxDef_13828 n j ⊆ S := by
    rintro v ⟨h_step_48919, aux_sym_6589⟩
    have h_step_6138 := aux_eq_lem_6599 aux_sym_10106 h_step_48919 hj0
    have h_step_13812 := aux_eq_lem_1909 aux_sym_10106 h_step_48919 hj1
    rcases aux_sym_6589 with aux_sym_6589 | aux_sym_6589 | aux_sym_6589
    · exact Or.inl ((aux_iff_lem_1383 v hx0).mp (by rw [h_step_6138, aux_sym_6589]; norm_num))
    · exact Or.inl ((aux_iff_lem_1383 v hx0).mp (by rw [h_step_6138, aux_sym_6589]; norm_num))
    · exact Or.inr ((aux_iff_lem_1383 v hx1).mp (by rw [h_step_13812, aux_sym_6589]; norm_num))
  have h_step_32314 : auxDef_4839 n M j ⊆ S := by
    rintro v ⟨h_step_48919, aux_sym_6589, -⟩
    have h_step_6138 := aux_eq_lem_6599 aux_sym_10106 h_step_48919 hj0
    exact Or.inl ((aux_iff_lem_1383 v hx0).mp (by rw [h_step_6138]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (aux_sym_7900 v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (auxDef_13828 n j).indicator L v +
      ∑ v ∈ T, (auxDef_4839 n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (aux_sym_7900 v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (aux_sym_7900 v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-aux_sym_7900 v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v aux_sym_6589 =>
      ideal_log_le_lem_10 hj0 hj1 aux_sym_10106 hn hM v ((hS.mem_toFinset).mp aux_sym_6589)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (aux_sym_7900 v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← finrank_log_eq_lem_6 hn]
    exact ideal_log_le_of_finset_lem_5 hn' T
  have h2 : ∑ v ∈ T, ((max (aux_sym_7900 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact ideal_log_le_of_finset_lem_5 hx0 T
  have h3 : ∑ v ∈ T, ((max (aux_sym_7900 v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact ideal_log_le_of_finset_lem_5 hx1 T
  have h4 : ∑ v ∈ T, ((max (-aux_sym_7900 v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact ideal_log_le_of_finset_lem_4 hx0 T
  have h_step_6129 := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (auxDef_13828 n j).indicator L v =
      auxDef_3661 (auxDef_13828 n j) * finrank ℚ F := by
    rw [h_step_39268 _ h_step_39188, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (auxDef_4839 n M j).indicator L v =
      auxDef_3661 (auxDef_4839 n M j) * finrank ℚ F := by
    rw [h_step_39268 _ h_step_32314, div_mul_cancel₀ _ hd.ne']
  have hsub := log_le_lem_588 x
  have hmid : finrankIdealLogDef_6 x ≤ log n + auxDef_3661 (auxDef_13828 n j) +
      auxDef_3661 (auxDef_4839 n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [h_step_13447, div_le_iff₀ hd]
    have h_step_54981 := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have aux_sym_2075 : ht x ≤ ht j + log 1728 := by
    have h := log_le_lem_452 j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left aux_sym_2075 hc
  have h_step_50117 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have h_step_17229 : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have h_step_47335 := mul_le_mul_of_nonneg_right h_step_50117 h_step_17229
  have aux_sym_5417 : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end AuxNs599
