module
public import Proofs.Measure.MeasureMvpolyFinset

public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MeasureTheory Set ENNReal

private def finsetSumDef_113 (a b : ℕ) (E V : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    V ^ (a + k) * (E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)

private def sumDef_98 (m : ℕ) (E : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E}

private def finsetSumDef_28 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E ∧ ∑ j ∈ X, v j < V}

private lemma finset_sum_mem_lem_20 {β : Type*} [AddCommMonoid β] {m : ℕ} (X : Finset (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ∈ X) (f : Fin (m + 1) → β) :
    ∑ j ∈ X, f j =
      f i + ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ X), f (i.succAbove k) := by
  have h : ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h, Fin.sum_univ_succAbove _ i, ite_eq_left hi, Finset.sum_filter]

private lemma measurable_le_lem_2 (m : ℕ) : MeasurableSet {v : Fin m → ℝ | ∀ j, 0 ≤ v j} := by
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)

private lemma measurable_lem_169 (m : ℕ) (E : ℝ) :
    MeasurableSet (sumDef_98 m E) :=
  (measurable_le_lem_2 m).inter
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)

private lemma measurable_of_finset_lem_2 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) :
    MeasurableSet (finsetSumDef_28 m X E V) :=
  (measurable_le_lem_2 m).inter
    ((measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const).inter
      (measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const))

private lemma measure_integral_eq_of_measurable_lem_5 {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume {v : Fin m → ℝ | Fin.insertNth i t v ∈ S} := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  rw [volume_pi, ← h.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage h.measurable)]
  rfl

private lemma integral_ennreal_eq_of_continuous_lem {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : Continuous g) (hg0 : ∀ t ∈ Icc 0 c, 0 ≤ g t)
    (aux_sym_7472 : ∀ t ∈ Ioo 0 c, F t = ENNReal.ofReal (g t)) (hout : ∀ t ∉ Icc 0 c, F t = 0) :
    ∫⁻ t, F t = ENNReal.ofReal (∫ t in (0)..c, g t) := by
  have h1 : ∫⁻ t, F t = ∫⁻ t in Icc 0 c, F t := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc 0 c
    · simp [ht]
    · simp [ht, hout t ht]
  rw [h1, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := c)).symm,
    setLIntegral_congr_fun measurableSet_Ioo aux_sym_7472, setLIntegral_congr Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))

private lemma aux_le_lem_1173 {m : ℕ} {E : ℝ} {v : Fin m → ℝ}
    (aux_sym_6589 : v ∈ sumDef_98 m E) : 0 ≤ E :=
  (Finset.sum_nonneg fun j _ => aux_sym_6589.1 j).trans aux_sym_6589.2

private lemma aux_iff_lem_2014 {m : ℕ} (i : Fin (m + 1)) (t E : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ sumDef_98 (m + 1) E ↔ 0 ≤ t ∧ v ∈ sumDef_98 m (E - t) := by
  simp only [sumDef_98, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, le_sub_iff_add_le', and_assoc]

private lemma measure_ennreal_le_lem_7 :
    ∀ (m : ℕ) (E : ℝ), 0 ≤ E → volume (sumDef_98 m E) = ENNReal.ofReal (E ^ m / m.factorial)
  | 0, E, hE => by
    have h : sumDef_98 0 E = univ := by
      ext v
      simp [sumDef_98, hE]
    rw [h, volume_pi, Measure.pi_univ]
    simp
  | m + 1, E, hE => by
    rw [measure_integral_eq_of_measurable_lem_5 0 (measurable_lem_169 _ _),
      integral_ennreal_eq_of_continuous_lem (g := fun t => (E - t) ^ m / m.factorial) hE
        (by fun_prop) ?_ ?_ ?_]
    · congr 1
      have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ m) E (a := 0) (b := E)
      rw [intervalIntegral.integral_div, h, integral_pow, Nat.factorial_succ]
      simp only [sub_self, sub_zero]
      push_cast
      field_simp
      ring
    · intro t ht
      have : 0 ≤ E - t := by linarith [ht.2]
      positivity
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ sumDef_98 (m + 1) E} =
          sumDef_98 m (E - t) := by
        ext v
        rw [mem_ofPred_eq, aux_iff_lem_2014]
        exact ⟨fun h => h.2, fun h => ⟨ht.1.le, h⟩⟩
      rw [h]
      exact measure_ennreal_le_lem_7 m (E - t) (by linarith [ht.2])
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ sumDef_98 (m + 1) E} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, aux_iff_lem_2014, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 aux_sym_6589
        have := aux_le_lem_1173 aux_sym_6589
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma finset_iff_lem_5 {m : ℕ} (X : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ X) (t E V : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ finsetSumDef_28 (m + 1) X E V ↔
      0 ≤ t ∧
        v ∈ finsetSumDef_28 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
  simp only [finsetSumDef_28, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, finset_sum_mem_lem_20 X hi,
    le_sub_iff_add_le', lt_sub_iff_add_lt', and_assoc]

private lemma aux_eq_lem_13910 (b : ℕ) (E V : ℝ) : finsetSumDef_113 0 b E V = E ^ b / b.factorial := by
  have h := add_pow V (E - V) b
  rw [show V + (E - V) = E by ring] at h
  rw [h, Finset.sum_div]
  unfold finsetSumDef_113
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ hk', zero_add]
  field_simp

private lemma integral_eq_lem_22 (a b : ℕ) (E V : ℝ) :
    ∫ t in (0)..V, finsetSumDef_113 a b (E - t) (V - t) = finsetSumDef_113 (a + 1) b E V := by
  have h : ∀ t, finsetSumDef_113 a b (E - t) (V - t) = ∑ k ∈ Finset.range (b + 1),
      (V - t) ^ (a + k) * ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)) := by
    intro t
    unfold finsetSumDef_113
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_sub_cancel_right]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (V - t) ^ (a + k) *
      ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial))).intervalIntegrable _ _]
  unfold finsetSumDef_113
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (a + k)) V (a := 0) (b := V)
  simp only [sub_self, sub_zero] at hc
  have h1 : ((a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [intervalIntegral.integral_mul_const, hc, integral_pow, show a + 1 + k = a + k + 1 by ring,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma aux_le_lem_3149 (a b : ℕ) {E V : ℝ} (hV : 0 ≤ V) (h_step_33882 : V ≤ E) :
    0 ≤ finsetSumDef_113 a b E V :=
  Finset.sum_nonneg fun k _ => div_nonneg
    (mul_nonneg (pow_nonneg hV _) (pow_nonneg (sub_nonneg.2 h_step_33882) _)) (by positivity)

private lemma measure_ennreal_le_lem_11 : ∀ (a m : ℕ) (X : Finset (Fin m)) (E V : ℝ), X.card = a →
    0 < V → V ≤ E → volume (finsetSumDef_28 m X E V) = ENNReal.ofReal (finsetSumDef_113 a (m - a) E V)
  | 0, m, X, E, V, hX, hV, h_step_33882 => by
    rw [Finset.card_eq_zero] at hX
    subst hX
    have h : finsetSumDef_28 m ∅ E V = sumDef_98 m E := by
      ext v
      simp [finsetSumDef_28, sumDef_98, hV]
    rw [h, measure_ennreal_le_lem_7 m E (hV.le.trans h_step_33882), Nat.sub_zero, aux_eq_lem_13910]
  | a + 1, 0, X, E, V, hX, hV, h_step_33882 => by
    have : X.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      exact x.elim0
    omega
  | a + 1, m + 1, X, E, V, hX, hV, h_step_33882 => by
    obtain ⟨i, hi⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    have hX' : (Finset.univ.filter (fun k => i.succAbove k ∈ X)).card = a := by
      have h := finset_sum_mem_lem_20 X hi (fun _ => (1 : ℕ))
      simp only [← Finset.card_eq_sum_ones] at h
      omega
    rw [measure_integral_eq_of_measurable_lem_5 i (measurable_of_finset_lem_2 _ _ _ _),
      integral_ennreal_eq_of_continuous_lem (g := fun t => finsetSumDef_113 a (m - a) (E - t) (V - t))
        hV.le (by unfold finsetSumDef_113; fun_prop) ?_ ?_ ?_]
    · rw [integral_eq_lem_22, show m + 1 - (a + 1) = m - a by omega]
    · intro t ht
      exact aux_le_lem_3149 _ _ (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ finsetSumDef_28 (m + 1) X E V} =
          finsetSumDef_28 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
        ext v
        simp [finset_iff_lem_5 X hi, ht.1.le]
      rw [h]
      exact measure_ennreal_le_lem_11 a m _ (E - t) (V - t) hX' (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ finsetSumDef_28 (m + 1) X E V} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, finset_iff_lem_5 X hi, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 aux_sym_6589
        have := (Finset.sum_nonneg fun j _ => aux_sym_6589.1 j).trans_lt aux_sym_6589.2.2
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma aux_eq_lem_14164 (n : ℕ) (hn : 1 ≤ n) (E V : ℝ) (hE : 0 < E) :
    finsetSumDef_113 n (n - 1) E V = E ^ (2 * n - 1) / (2 * n - 1).factorial * finsetSumDef_6 n (V / E) := by
  unfold finsetSumDef_113 finsetSumDef_6
  rw [Finset.mul_sum, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  have h1 : n + k ≤ 2 * n - 1 := by omega
  have h2 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
  have h3 : 2 * n - 1 = (n + k) + (n - 1 - k) := by omega
  have f1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : ((n - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have aux_sym_2616 : (((n + k) + (n - 1 - k)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ h1, h2, h3, pow_add, one_sub_div hE.ne', div_pow, div_pow]
  field_simp
  ring

theorem aux_lem_33241 : measureFinsetCardDef := by
  intro n w X E V hn hw hX hE hV h_step_33882
  have aux_sym_8200 : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  have hL : ∀ u, Matrix.toLin' (Matrix.diagonal w) u = fun j => w j * u j := fun u => by
    ext j
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have aux_sym_6395 : LinearMap.det (Matrix.toLin' (Matrix.diagonal w)) = ∏ j, w j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : ∀ S, volume (Matrix.toLin' (Matrix.diagonal w) ⁻¹' S) =
      ENNReal.ofReal (∏ j, w j)⁻¹ * volume S := by
    intro S
    rw [Measure.addHaar_preimage_linearMap _ (by rw [aux_sym_6395]; exact aux_sym_8200.ne'), aux_sym_6395,
      abs_of_pos (inv_pos.2 aux_sym_8200)]
  have hnn : ∀ j (x : ℝ), 0 ≤ w j * x ↔ 0 ≤ x := fun j x => mul_nonneg_iff_of_pos_left (hw j)
  have h_step_26491 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
      ∑ j ∈ X, w j * u j < V} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' finsetSumDef_28 (2 * n - 1) X E V := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, finsetSumDef_28, hnn]
  have h_step_45923 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' sumDef_98 (2 * n - 1) E := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, sumDef_98, hnn]
  have hfac : (0 : ℝ) < (2 * n - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · rw [h_step_26491, hpre]
    rcases hV.eq_or_lt with h0 | h0
    · subst h0
      have h : finsetSumDef_28 (2 * n - 1) X E 0 = ∅ := by
        ext v
        simp only [finsetSumDef_28, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h _ => Finset.sum_nonneg fun j _ => h j
      have hb : finsetSumDef_6 n (0 / E) = 0 := by
        rw [zero_div]
        exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega)]; ring
      rw [h, measure_empty, mul_zero, hb]
      simp
    · rw [measure_ennreal_le_lem_11 n _ X E V hX h0 h_step_33882, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 aux_sym_8200.le),
        ENNReal.toReal_ofReal (aux_le_lem_3149 _ _ h0.le h_step_33882),
        show 2 * n - 1 - n = n - 1 by omega,
        aux_eq_lem_14164 n hn E V hE]
      field_simp
  · rw [h_step_45923, hpre, measure_ennreal_le_lem_7 _ E hE.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 aux_sym_8200.le), ENNReal.toReal_ofReal (by positivity)]
    field_simp

end aux_sym_5167.AuxNs191
