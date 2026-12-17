module

public import Proofs.Measure.MeasurePolyZmod6
public import Proofs.Measure.MeasurableMeasureIntegralLt5
public import Proofs.Measure.MeasureIntegralZmodEq4

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

theorem integral_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (h_step_16124 : U ⊆ aux_decl_165 p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂measureEnnrealDef p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => aux_sym_9833.Cone.aux_lt_lem_227 hW (h_step_16124 hμ)
  rw [aux_sym_9833.integral_eq_of_prime_lem (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem integral_indicator_eq_of_measurable_lem_3 {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) (f : ℝ → ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) (aux_sym_9833.aux_sym_23 p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold integralPrimeNnrealDef
  rw [integral_eq_of_prime_lem_4 hW h_step_16124 (g := fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p (U.indicator 1) μ)
    (fun μ hμ => by simp [aux_sym_9833.aux_sym_23, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [aux_sym_9833.aux_sym_23, hμ, h_step_16124 hμ]

theorem integral_indicator_eq_of_measurable_lem {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) (f : ℝ → ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (U.indicator 1)) (aux_sym_9833.aux_sym_23 p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold integralPrimeNnrealDef
  rw [integral_eq_of_prime_lem_4 hW h_step_16124 (g := fun μ => (aux_sym_9833.aux_sym_23 p (U.indicator 1) μ : ℝ) * aux_sym_9833.aux_sym_23 p f μ)
    (fun μ hμ => by simp [aux_sym_9833.aux_sym_23, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [aux_sym_9833.aux_sym_23, hμ, h_step_16124 hμ]

theorem integral_indicator_eq_of_measurable_lem_2 {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) : integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold integralPrimeNnrealDef_3
  rw [integral_eq_of_prime_lem_4 hW h_step_16124 (g := fun μ => (aux_sym_9833.aux_sym_23 p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [aux_sym_9833.aux_sym_23, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [aux_sym_9833.aux_sym_23, hμ, h_step_16124 hμ]

theorem finset_sum_lt_lem_3 {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem finset_sum_mem_lem_81 (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem aux_eq_lem_6386 (r : ℕ) : (aux_sym_7106 r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have h_step_44587 : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have h_step_21217 : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have aux_sym_514 : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [aux_sym_514] at h_step_21217
  unfold aux_sym_7106
  linarith

theorem integral_of_measurable_prime_lem {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    aux_sym_9833.Cone.aux_decl_156 p n (k • aux_sym_9833.Cone.auxDef_5939 r γ) (aux_sym_9833.aux_sym_55 m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold aux_sym_9833.Cone.aux_decl_156
  rw [← finset_sum_lt_lem_3 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have h_step_39101 : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [aux_sym_9833.aux_sym_55, if_pos hj, Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, if_pos h_step_39101]
    rw [integral_indicator_eq_of_measurable_lem_3 hW hU h_step_16124, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [aux_sym_9833.aux_sym_55, if_neg hj, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]

theorem integral_eq_of_measurable_prime_lem {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) {n m : ℕ} (hmn : m ≤ n) :
    aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_9833.aux_sym_55 m U) = m * ∫ μ in U, 1 / μ := by
  unfold aux_sym_9833.Cone.aux_sym_127
  rw [← finset_sum_lt_lem_3 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [aux_sym_9833.aux_sym_55, if_pos hj]
    exact integral_indicator_eq_of_measurable_lem_2 hW hU h_step_16124
  · rw [if_neg hj]
    simp [aux_sym_9833.aux_sym_55, if_neg hj, integralPrimeNnrealDef_3, aux_sym_9833.aux_sym_23]

theorem integral_finset_mem_of_measurable_lem {p : ℕ} [Fact p.Prime] (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_9833.aux_sym_55 m U j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← finset_sum_lt_lem_3 hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [aux_sym_9833.aux_sym_55, if_pos hj]
    rw [integral_indicator_eq_of_measurable_lem hW hU h_step_16124]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(aux_sym_9833.Cone.aux_lt_lem_227 hW (h_step_16124 hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [aux_sym_9833.aux_sym_55, if_neg hj, integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]

theorem aux_le_lem_5772 {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    aux_sym_9833.aux_sym_55 m U j μ ≤ aux_sym_9833.aux_sym_55 m' U j' μ := by
  unfold aux_sym_9833.aux_sym_55
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem integral_eq_of_measurable_prime_lem_2 (hW : aux_sym_9833.auxDef_5356) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (h_step_16124 : U ⊆ aux_decl_165 p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    primeSumDef p n (auxDef_280 r r γ) (auxDef_13024 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + aux_sym_7106 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      primeDef_70 p n (auxDef_280 r r γ) (auxDef_13024 r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - aux_sym_7106 r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      primeFinsetSumDef_8 p n (auxDef_13024 r U) = (aux_sym_7106 r : ℝ) * ∫ μ in U, μ / μ ∧
      aux_sym_8858 p n (auxDef_13024 r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      auxDef_3059 n (auxDef_13024 r U) ∧ auxDef_13596 p (auxDef_13024 r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold primeSumDef
    have hi : ∀ i : Fin (r + 1), aux_sym_9833.Cone.aux_decl_156 p n (auxDef_280 r r γ i) (auxDef_13024 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      integral_of_measurable_prime_lem hW hU h_step_16124 (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, finset_sum_mem_lem_81, aux_eq_lem_6386]
    ring
  · unfold primeDef_70 primeSumDef
    have hi : ∀ i : Fin (r + 1), aux_sym_9833.Cone.aux_decl_156 p n (auxDef_280 r r γ i) ((auxDef_13024 r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have h_step_28251 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold auxDef_13024
      rw [h_step_28251]
      exact integral_of_measurable_prime_lem hW hU h_step_16124 (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, finset_sum_mem_lem_81, aux_eq_lem_6386]
    ring
  · unfold primeFinsetSumDef_8
    have hi : ∀ i : Fin (r + 1), aux_sym_7793 r i * ∑ j ∈ Finset.range n,
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_13024 r U i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (aux_sym_7793 r i * ·) (integral_finset_mem_of_measurable_lem hW hU h_step_16124 (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, finset_sum_mem_lem_81, aux_eq_lem_6386]
    ring
  · unfold aux_sym_8858
    have hi : ∀ i : Fin (r + 1), aux_sym_9833.Cone.aux_sym_127 p n (auxDef_13024 r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      integral_eq_of_measurable_prime_lem hW hU h_step_16124 (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, finset_sum_mem_lem_81]
    ring
  · exact fun i => aux_lem_710 (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact aux_le_lem_5772 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact aux_le_lem_5772 (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end aux_sym_10207.Filter.AuxNs1219
