module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureZmodNs44

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem eq_of_nnreal_lem_333 (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) (d • b) = (c : ℝ) * d * integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem of_nnreal_lem_3 (c : ℝ≥0) (P : aux_sym_2427) (h η : ℝ) : (c • P).aux_sym_3831 h η = c • P.aux_sym_3831 h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [aux_sym_2427.aux_sym_3831, hμ]

theorem dist_le_of_zmod_nnreal_lem_11 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (J' : w.AuxNs3805 sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.le_of_nnreal_lem_24 w hX
  have h2 := J'.le_of_nnreal_lem_24 w hX
  have h3 := J.aux_le_lem_3977 w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_step_4308 : 0 ≤ E := by
    have := sc.aux_sym_1729
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
    positivity
  have hG : (c : ℝ) ^ 2 * integralNnrealFinsetDef sc.n a a + (d : ℝ) ^ 2 * integralNnrealFinsetDef sc.n b b -
      2 * (c * d * integralNnrealFinsetDef sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * integralNnrealFinsetDef sc.n a a = integralNnrealFinsetDef sc.n (c • a) (c • a) := by
      rw [eq_of_nnreal_lem_333]; ring
    have e2 : (d : ℝ) ^ 2 * integralNnrealFinsetDef sc.n b b = integralNnrealFinsetDef sc.n (d • b) (d • b) := by
      rw [eq_of_nnreal_lem_333]; ring
    have aux_sym_7858 : (c : ℝ) * d * integralNnrealFinsetDef sc.n a b = integralNnrealFinsetDef sc.n (c • a) (d • b) := by
      rw [eq_of_nnreal_lem_333]
    rw [e1, e2, aux_sym_7858, hcd]
    ring
  have aux_sym_5488 : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * aux_sym_2804 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * aux_sym_2804 (J'.Y X) ^ 2 - 2 * (c * d * aux_sym_6129 (J.Y X) (J'.Y X)) := by
    have hip : aux_sym_6129 (c • J.Y X) (d • J'.Y X) = c * d * aux_sym_6129 (J.Y X) (J'.Y X) := by
      rw [aux_sym_3973]
    rw [← hip]
    unfold aux_sym_6129
    rw [aux_eq_lem_14871, aux_eq_lem_14871]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have aux_sym_6653 : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_step_52102 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_step_4308, aux_sym_5488]
    have aux_sym_5336 : (c : ℝ) ^ 2 * aux_sym_2804 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (integralNnrealFinsetDef sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have aux_sym_5555 : (d : ℝ) ^ 2 * aux_sym_2804 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (integralNnrealFinsetDef sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have aux_sym_3657 : (c : ℝ) * d * (integralNnrealFinsetDef sc.n a b - E) ≤ c * d * aux_sym_6129 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 aux_sym_6653)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 aux_sym_6653) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem aux_le_lem_8143 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : AuxNs259.auxDef_13334 r η k₀ i j k ≤ 1 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem aux_eq_zero_lem_829 {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    AuxNs259.auxDef_13334 r η k₀ i j k = 0 := by
  unfold AuxNs259.auxDef_13334 AuxNs259.aux_sym_165
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem aux_le_lem_8830 {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : AuxNs259.auxDef_13334 r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < logDef_79 η := by
  unfold AuxNs259.auxDef_13334 at h
  unfold logDef_79
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem of_nnreal_lem_173 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) {P : aux_sym_2427} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (h_step_43154 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ AuxNs259.auxDef_13334 r η k₀ i j k) :
    (c • P).AuxNs149 r k₀ (logDef_79 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.fld_2639
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := h_step_43154 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' h_step_34372 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k h_step_34372
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (aux_le_lem_8143 r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (aux_eq_zero_lem_829 hN.fld_2639 η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine aux_le_lem_8830 (r := r) hN.fld_2681 hN.fld_2185 i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end aux_sym_10207.AuxNs200.MeasureZmodNs44
