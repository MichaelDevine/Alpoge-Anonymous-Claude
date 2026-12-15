module
public import Proofs.PolynomialRings.RothNcardAbsSum

public section

noncomputable section
namespace Arithmetic2.Roth
open MeasureTheory Set ENNReal

private def sumDef_486 (a b : ℕ) (E V : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (b + 1),
    V ^ (a + k) * (E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)

private def IsAbsSumLePred16 (m : ℕ) (E : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E}

private def IsAbsSumLePred10 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) : Set (Fin m → ℝ) :=
  {v | (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ E ∧ ∑ j ∈ X, v j < V}

private lemma sum_mem_lem_482 {β : Type*} [AddCommMonoid β] {m : ℕ} (X : Finset (Fin (m + 1)))
    {i : Fin (m + 1)} (hi : i ∈ X) (f : Fin (m + 1) → β) :
    ∑ j ∈ X, f j =
      f i + ∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ X), f (i.succAbove k) := by
  have h : ∑ j ∈ X, f j = ∑ j, if j ∈ X then f j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [h, Fin.sum_univ_succAbove _ i, ite_eq_left hi, Finset.sum_filter]

private lemma measurable_abs_le_lem_2 (m : ℕ) : MeasurableSet {v : Fin m → ℝ | ∀ j, 0 ≤ v j} := by
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)

private lemma measurable_prop_lem_86 (m : ℕ) (E : ℝ) :
    MeasurableSet (IsAbsSumLePred16 m E) :=
  (measurable_abs_le_lem_2 m).inter
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)

private lemma measurable_prop_lem_54 (m : ℕ) (X : Finset (Fin m)) (E V : ℝ) :
    MeasurableSet (IsAbsSumLePred10 m X E V) :=
  (measurable_abs_le_lem_2 m).inter
    ((measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
      measurable_const).inter
      (measurableSet_lt (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
        measurable_const))

private lemma abs_integral_mem_of_measurable_lem {m : ℕ} (i : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume {v : Fin m → ℝ | Fin.insertNth i t v ∈ S} := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  rw [volume_pi, ← h.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (hS.preimage h.measurable)]
  rfl

private lemma integral_eq_of_cont_lem_2 {F : ℝ → ℝ≥0∞} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hg : Continuous g) (hg0 : ∀ t ∈ Icc 0 c, 0 ≤ g t)
    (core_arithmetic_prop_lem_2620 : ∀ t ∈ Ioo 0 c, F t = ENNReal.ofReal (g t)) (hout : ∀ t ∉ Icc 0 c, F t = 0) :
    ∫⁻ t, F t = ENNReal.ofReal (∫ t in (0)..c, g t) := by
  have h1 : ∫⁻ t, F t = ∫⁻ t in Icc 0 c, F t := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    ext t
    by_cases ht : t ∈ Icc 0 c
    · simp [ht]
    · simp [ht, hout t ht]
  rw [h1, setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := c)).symm,
    setLIntegral_congr_fun measurableSet_Ioo core_arithmetic_prop_lem_2620, setLIntegral_congr Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le hc, ofReal_integral_eq_lintegral_ofReal]
  · exact hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun t ht => hg0 t (Ioc_subset_Icc_self ht))

private lemma convex_measure_le_lem_490 {m : ℕ} {E : ℝ} {v : Fin m → ℝ}
    (core_arithmetic_eq_lem_15176 : v ∈ IsAbsSumLePred16 m E) : 0 ≤ E :=
  (Finset.sum_nonneg fun j _ => core_arithmetic_eq_lem_15176.1 j).trans core_arithmetic_eq_lem_15176.2

private lemma convex_measure_iff_lem_346 {m : ℕ} (i : Fin (m + 1)) (t E : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ IsAbsSumLePred16 (m + 1) E ↔ 0 ≤ t ∧ v ∈ IsAbsSumLePred16 m (E - t) := by
  simp only [IsAbsSumLePred16, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, le_sub_iff_add_le', and_assoc]

private lemma convex_measure_eq_of_abs_lem_20 :
    ∀ (m : ℕ) (E : ℝ), 0 ≤ E → volume (IsAbsSumLePred16 m E) = ENNReal.ofReal (E ^ m / m.factorial)
  | 0, E, hE => by
    have h : IsAbsSumLePred16 0 E = univ := by
      ext v
      simp [IsAbsSumLePred16, hE]
    rw [h, volume_pi, Measure.pi_univ]
    simp
  | m + 1, E, hE => by
    rw [abs_integral_mem_of_measurable_lem 0 (measurable_prop_lem_86 _ _),
      integral_eq_of_cont_lem_2 (g := fun t => (E - t) ^ m / m.factorial) hE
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
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ IsAbsSumLePred16 (m + 1) E} =
          IsAbsSumLePred16 m (E - t) := by
        ext v
        rw [mem_ofPred_eq, convex_measure_iff_lem_346]
        exact ⟨fun h => h.2, fun h => ⟨ht.1.le, h⟩⟩
      rw [h]
      exact convex_measure_eq_of_abs_lem_20 m (E - t) (by linarith [ht.2])
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth 0 t v ∈ IsAbsSumLePred16 (m + 1) E} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, convex_measure_iff_lem_346, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 core_arithmetic_eq_lem_15176
        have := convex_measure_le_lem_490 core_arithmetic_eq_lem_15176
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma convex_measure_iff_lem_74 {m : ℕ} (X : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : i ∈ X) (t E V : ℝ) (v : Fin m → ℝ) :
    Fin.insertNth i t v ∈ IsAbsSumLePred10 (m + 1) X E V ↔
      0 ≤ t ∧
        v ∈ IsAbsSumLePred10 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
  simp only [IsAbsSumLePred10, mem_ofPred_eq, Fin.forall_iff_succAbove i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ i, sum_mem_lem_482 X hi,
    le_sub_iff_add_le', lt_sub_iff_add_lt', and_assoc]

private lemma convex_measure_eq_lem_6426 (b : ℕ) (E V : ℝ) : sumDef_486 0 b E V = E ^ b / b.factorial := by
  have h := add_pow V (E - V) b
  rw [show V + (E - V) = E by ring] at h
  rw [h, Finset.sum_div]
  unfold sumDef_486
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ hk', zero_add]
  field_simp

private lemma integral_eq_lem_86 (a b : ℕ) (E V : ℝ) :
    ∫ t in (0)..V, sumDef_486 a b (E - t) (V - t) = sumDef_486 (a + 1) b E V := by
  have h : ∀ t, sumDef_486 a b (E - t) (V - t) = ∑ k ∈ Finset.range (b + 1),
      (V - t) ^ (a + k) * ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial)) := by
    intro t
    unfold sumDef_486
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_sub_sub_cancel_right]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (by fun_prop : Continuous fun t : ℝ => (V - t) ^ (a + k) *
      ((E - V) ^ (b - k) / ((a + k).factorial * (b - k).factorial))).intervalIntegrable _ _]
  unfold sumDef_486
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

private lemma convex_measure_le_lem_1276 (a b : ℕ) {E V : ℝ} (hV : 0 ≤ V) (h_step_hyp_38376 : V ≤ E) :
    0 ≤ sumDef_486 a b E V :=
  Finset.sum_nonneg fun k _ => div_nonneg
    (mul_nonneg (pow_nonneg hV _) (pow_nonneg (sub_nonneg.2 h_step_hyp_38376) _)) (by positivity)

private lemma convex_measure_eq_of_card_abs_lem_2 : ∀ (a m : ℕ) (X : Finset (Fin m)) (E V : ℝ), X.card = a →
    0 < V → V ≤ E → volume (IsAbsSumLePred10 m X E V) = ENNReal.ofReal (sumDef_486 a (m - a) E V)
  | 0, m, X, E, V, hX, hV, h_step_hyp_38376 => by
    rw [Finset.card_eq_zero] at hX
    subst hX
    have h : IsAbsSumLePred10 m ∅ E V = IsAbsSumLePred16 m E := by
      ext v
      simp [IsAbsSumLePred10, IsAbsSumLePred16, hV]
    rw [h, convex_measure_eq_of_abs_lem_20 m E (hV.le.trans h_step_hyp_38376), Nat.sub_zero, convex_measure_eq_lem_6426]
  | a + 1, 0, X, E, V, hX, hV, h_step_hyp_38376 => by
    have : X.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      exact x.elim0
    omega
  | a + 1, m + 1, X, E, V, hX, hV, h_step_hyp_38376 => by
    obtain ⟨i, hi⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
    have hX' : (Finset.univ.filter (fun k => i.succAbove k ∈ X)).card = a := by
      have h := sum_mem_lem_482 X hi (fun _ => (1 : ℕ))
      simp only [← Finset.card_eq_sum_ones] at h
      omega
    rw [abs_integral_mem_of_measurable_lem i (measurable_prop_lem_54 _ _ _ _),
      integral_eq_of_cont_lem_2 (g := fun t => sumDef_486 a (m - a) (E - t) (V - t))
        hV.le (by unfold sumDef_486; fun_prop) ?_ ?_ ?_]
    · rw [integral_eq_lem_86, show m + 1 - (a + 1) = m - a by omega]
    · intro t ht
      exact convex_measure_le_lem_1276 _ _ (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ IsAbsSumLePred10 (m + 1) X E V} =
          IsAbsSumLePred10 m (Finset.univ.filter (fun k => i.succAbove k ∈ X)) (E - t) (V - t) := by
        ext v
        simp [convex_measure_iff_lem_74 X hi, ht.1.le]
      rw [h]
      exact convex_measure_eq_of_card_abs_lem_2 a m _ (E - t) (V - t) hX' (by linarith [ht.2]) (by linarith)
    · intro t ht
      have h : {v : Fin m → ℝ | Fin.insertNth i t v ∈ IsAbsSumLePred10 (m + 1) X E V} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, convex_measure_iff_lem_74 X hi, mem_empty_iff_false, iff_false,
          not_and]
        intro h0 core_arithmetic_eq_lem_15176
        have := (Finset.sum_nonneg fun j _ => core_arithmetic_eq_lem_15176.1 j).trans_lt core_arithmetic_eq_lem_15176.2.2
        exact ht ⟨h0, by linarith⟩
      rw [h, measure_empty]

private lemma convex_measure_eq_lem_6544 (n : ℕ) (hn : 1 ≤ n) (E V : ℝ) (hE : 0 < E) :
    sumDef_486 n (n - 1) E V = E ^ (2 * n - 1) / (2 * n - 1).factorial * sumDef_52 n (V / E) := by
  unfold sumDef_486 sumDef_52
  rw [Finset.mul_sum, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k < n := Finset.mem_range.1 hk
  have h1 : n + k ≤ 2 * n - 1 := by omega
  have h2 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
  have h3 : 2 * n - 1 = (n + k) + (n - 1 - k) := by omega
  have f1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f2 : ((n - 1 - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have linear_recurrence_eq_lem_228 : (((n + k) + (n - 1 - k)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [Nat.cast_choose ℝ h1, h2, h3, pow_add, one_sub_div hE.ne', div_pow, div_pow]
  field_simp
  ring

theorem prod_lt_lem_64 : IsCardAbsSumLePred4 := by
  intro n w X E V hn hw hX hE hV h_step_hyp_38376
  have mvpoly_poly_tot_deg_le_lem_206 : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  have hL : ∀ u, Matrix.toLin' (Matrix.diagonal w) u = fun j => w j * u j := fun u => by
    ext j
    simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have diff_det_eq_of_matrix_lem_6 : LinearMap.det (Matrix.toLin' (Matrix.diagonal w)) = ∏ j, w j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hpre : ∀ S, volume (Matrix.toLin' (Matrix.diagonal w) ⁻¹' S) =
      ENNReal.ofReal (∏ j, w j)⁻¹ * volume S := by
    intro S
    rw [Measure.addHaar_preimage_linearMap _ (by rw [diff_det_eq_of_matrix_lem_6]; exact mvpoly_poly_tot_deg_le_lem_206.ne'), diff_det_eq_of_matrix_lem_6,
      abs_of_pos (inv_pos.2 mvpoly_poly_tot_deg_le_lem_206)]
  have hnn : ∀ j (x : ℝ), 0 ≤ w j * x ↔ 0 ≤ x := fun j x => mul_nonneg_iff_of_pos_left (hw j)
  have h_eq_hyp_4572 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧
      ∑ j ∈ X, w j * u j < V} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' IsAbsSumLePred10 (2 * n - 1) X E V := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, IsAbsSumLePred10, hnn]
  have h_step_hyp_51864 : {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} =
      Matrix.toLin' (Matrix.diagonal w) ⁻¹' IsAbsSumLePred16 (2 * n - 1) E := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, hL, IsAbsSumLePred16, hnn]
  have hfac : (0 : ℝ) < (2 * n - 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  refine ⟨?_, ?_⟩
  · rw [h_eq_hyp_4572, hpre]
    rcases hV.eq_or_lt with h0 | h0
    · subst h0
      have h : IsAbsSumLePred10 (2 * n - 1) X E 0 = ∅ := by
        ext v
        simp only [IsAbsSumLePred10, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun h _ => Finset.sum_nonneg fun j _ => h j
      have hb : sumDef_52 n (0 / E) = 0 := by
        rw [zero_div]
        exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (by omega)]; ring
      rw [h, measure_empty, mul_zero, hb]
      simp
    · rw [convex_measure_eq_of_card_abs_lem_2 n _ X E V hX h0 h_step_hyp_38376, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.2 mvpoly_poly_tot_deg_le_lem_206.le),
        ENNReal.toReal_ofReal (convex_measure_le_lem_1276 _ _ h0.le h_step_hyp_38376),
        show 2 * n - 1 - n = n - 1 by omega,
        convex_measure_eq_lem_6544 n hn E V hE]
      field_simp
  · rw [h_step_hyp_51864, hpre, convex_measure_eq_of_abs_lem_20 _ E hE.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.2 mvpoly_poly_tot_deg_le_lem_206.le), ENNReal.toReal_ofReal (by positivity)]
    field_simp

end Arithmetic2.Roth
