module
public import Proofs.ArtinGalois.ArtinDedekindLSeriesBlockLogLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1634LocalLogLtPred4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ConvexMeasureNs456

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def logExpDef (E : SchemesCurvesNs564 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610))) (Real.log (a₀ / E.expDef_24 j))

def logExpDef_10 (E : SchemesCurvesNs564 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.expDef_24 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)))

open Classical in
def IsLogExpCardExistsPred (E : SchemesCurvesNs564 L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.CoreArithmeticNs2718).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_24 j)

theorem log_exp_card_exists_lem (E : SchemesCurvesNs564 L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (IsLogExpCardExistsPred E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_24 j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact ConvexMeasureNs1634.convex_measure_eq_of_log_exp_lem E ha s1.1 s1.2 s2.1 s2.2

theorem integrable_prop_of_measurable_abs_lem_18 {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem integrable_sum_mem_of_measurable_lem {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine integrable_prop_of_measurable_abs_lem_18 (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem integral_le_lem_4 {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem sum_integral_le_lem {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => integrable_prop_of_measurable_abs_lem_18 (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => integral_le_lem_4 hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem convex_measure_eq_lem_1460 {E : SchemesCurvesNs564 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.CardLogExpStruct a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.val_fld_4422
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ S k τ u := h.nonneg k τ u
  have matrix_eq_lem_224 : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := core_arithmetic_le_lem_1142.trans hnr
  have h_ne_zero_hyp_34 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg core_arithmetic_eq_zero_lem_46 (sub_nonneg.2 this)]
  have h_step_hyp_31066 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left matrix_eq_lem_224 hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have val_fld_4140 : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have h_le_hyp_6322 : 0 ≤ r * n * a₀ := by positivity
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ j, 0 < E.expDef_24 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.expDef_24 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast SchemesCurvesNs564.convex_measure_eq_lem_1926 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (polynomial_rings_le_of_mvpoly_poly_lem_152 j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have MatrixLinearNs352 : 0 ≤ ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_le_hyp_6322) _
  have PolynomialRingsNs1402 : 0 ≤ ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_le_hyp_6322) _
  have PolynomialRingsNs736 : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_step_hyp_31066 he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨h_lt_hyp_1102, h_step_hyp_42852⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have h_step_hyp_23764 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have h_eq_hyp_1946 : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.expDef_24 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    ConvexMeasureNs1634.log_eq_lem_32 E ha
  have hlo : ∀ j, Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.artinGaloisDef_610 := ConvexMeasureNs1634.log_exp_eq_lem_6 E ha
  have h_log_le_hyp_546 : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := h_log_le_hyp_546 ▸ Real.log_lt_log hβ h_lt_hyp_1102
  have h3 : a₀ * Real.exp (-u) ≤ E.expDef_24 E.CoreArithmeticNs2718 := h_step_hyp_42852.trans (ConvexMeasureNs1634.exp_le_lem_588 E (Nat.sub_le _ _))
  have h5 : Real.log (E.expDef_24 E.CoreArithmeticNs2718) = Real.log E.g.β + E.CoreArithmeticNs2718 * E.N₁ * E.g.η := by
    unfold SchemesCurvesNs564.expDef_24
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.CoreArithmeticNs2718 * E.N₁ * E.g.η := h_log_le_hyp_546 ▸ h5 ▸ Real.log_le_log hμ0 h3
  have matrix_linear_exists_lem_1318 : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) val_fld_4140
  have cardSumDef_10 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.CoreArithmeticNs2718 := by
    rw [div_le_iff₀ val_fld_4140]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 matrix_linear_exists_lem_1318).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have h_step_hyp_17044 : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one matrix_linear_exists_lem_1318.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have matrix_linear_eq_lem_4026 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have h_step_hyp_45132 : j < E.CoreArithmeticNs2718 := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.CoreArithmeticNs2718 := Nat.ceil_le.2 cardSumDef_10
    omega
  have hu1 : u < Real.log (a₀ / E.expDef_24 j) := by
    have := (lt_div_iff₀ val_fld_4140).1 h_step_hyp_17044
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.expDef_24 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ val_fld_4140).1 matrix_linear_eq_lem_4026
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ u
  · have hPc : u ∈ logExpDef E a₀ j := ⟨hlj, hu1⟩
    have h_le_hyp_10054 := polynomial_rings_le_of_mvpoly_poly_lem_152 j
    have h_step_hyp_57644 : E.expDef_24 j < a₀ * Real.exp (-u) := by
      have core_arithmetic_eq_lem_23628 := (Real.lt_log_iff_exp_lt (div_pos ha h_le_hyp_10054)).1 hu1
      rw [lt_div_iff₀ h_le_hyp_10054] at core_arithmetic_eq_lem_23628
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have h_exp_hyp_12 : a₀ * Real.exp (-u) ≤ E.expDef_24 j * Real.exp E.artinGaloisDef_610 := by
      have core_arithmetic_eq_lem_23628 := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at core_arithmetic_eq_lem_23628
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have h_mem_hyp_122 : a₀ * Real.exp (-u) ∈ E.artinGaloisDef_566 j := by
      rw [ConvexMeasureNs1634.exp_mono_eq_lem_2 E j]
      exact ⟨h_step_hyp_57644, h_exp_hyp_12⟩
    by_cases hb : j ∈ IsLogExpCardExistsPred E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (logExpDef E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => h_le_hyp_6322) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have core_arithmetic_eq_lem_15176 : ∀ v ∈ s, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 h_step_hyp_45132, v, hvs, hc.1, hc.2⟩)
      have hconst := ConvexMeasureNs1634.log_mem_of_exp_lem E ha (hs k) core_arithmetic_eq_lem_15176 h_mem_hyp_122
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        ConvexMeasureNs1634.log_eq_lem_216 (fun τ' u' => h.nat k τ' u') h_mem_hyp_122 hconst
      rw [h_eq_hyp_1946] at hF
      have hlen0 : 0 ≤ E.artinGaloisDef_610 := by unfold SchemesCurvesNs564.artinGaloisDef_610; exact mul_nonneg (by linarith) hη.le
      have h_le_hyp_4934 : E.artinGaloisDef_610 ≤ (E.N₁ : ℝ) * E.g.η := by unfold SchemesCurvesNs564.artinGaloisDef_610; linarith
      have val_fld_2332 : a₀ * Real.exp (-u) - E.expDef_24 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.expDef_24 j := div_pos hμ0 h_le_hyp_10054
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.expDef_24 j) ≤ E.artinGaloisDef_610 := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ h_le_hyp_10054]
          linarith
        rw [inv_div] at g1
        have coreArithmeticDef_2204 : a₀ * Real.exp (-u) - E.expDef_24 j = a₀ * Real.exp (-u) * (1 - E.expDef_24 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [coreArithmeticDef_2204]
        calc a₀ * Real.exp (-u) * (1 - E.expDef_24 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.artinGaloisDef_610 :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul h_step_hyp_23764 h_le_hyp_4934 hlen0 ha.le
      have h_dvd_hyp_98 : E.expDef_24 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ =>
          E.expDef_24 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (logExpDef E a₀ j').indicator (fun _ => E.expDef_24 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 h_step_hyp_45132)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at h_dvd_hyp_98
      have h_eq_hyp_32 : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.expDef_24 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.expDef_24 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have h_step_hyp_48100 : (a₀ * Real.exp (-u) - E.expDef_24 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul val_fld_2332 h_step_hyp_31066 h_ne_zero_hyp_34 (by positivity)
      have h_step_hyp_13094 : E.expDef_24 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.expDef_24 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_10054.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ logExpDef_10 E a₀ j := by
      simp only [logExpDef_10, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (logExpDef_10 E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => h_le_hyp_6322) _) (Finset.mem_range.2 h_step_hyp_45132)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem convex_measure_le_of_measurable_lem_16 {E : SchemesCurvesNs564 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.CardLogExpStruct a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, E.artinGaloisDef_610 * E.expDef_24 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.artinGaloisDef_610 + E.CoreArithmeticNs2718 * E.g.η) := by
  classical
  obtain ⟨s, h_le_hyp_5314, hs⟩ := h.matrix_linear_exists_lem_284 τ
  have ha := h.val_fld_4422
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := core_arithmetic_le_lem_1142.trans hnr
  have h_le_hyp_6322 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  have hη := E.g.val_fld_6058
  have hlen0 : 0 ≤ E.artinGaloisDef_610 := by unfold SchemesCurvesNs564.artinGaloisDef_610; exact mul_nonneg (by linarith) hη.le
  have hB : ((IsLogExpCardExistsPred E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (log_exp_card_exists_lem E ha s).trans h_le_hyp_5314
  have hlo : ∀ j, Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) = Real.log (a₀ / E.expDef_24 j) - E.artinGaloisDef_610 := by
    intro j
    rw [ConvexMeasureNs1634.log_exp_eq_lem_6 E ha, ConvexMeasureNs1634.log_eq_lem_32 E ha]
  have hψ : ∀ j, 0 ≤ E.expDef_24 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast SchemesCurvesNs564.convex_measure_eq_lem_1926 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.val_fld_5168 (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine integrable_prop_of_measurable_abs_lem_18 (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have core_arithmetic_eq_zero_lem_46 : 0 ≤ S k τ u := h.nonneg k τ u
    have matrix_eq_lem_224 : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have h_ne_zero_hyp_34 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg core_arithmetic_eq_zero_lem_46 (sub_nonneg.2 this)]
    have h_step_hyp_31066 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left matrix_eq_lem_224 hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_step_hyp_31066 he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have core_arithmetic_le_lem_4728 := integrable_sum_mem_of_measurable_lem (Finset.range E.CoreArithmeticNs2718) (logExpDef E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.expDef_24 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have core_arithmetic_le_lem_2850 := integrable_sum_mem_of_measurable_lem (IsLogExpCardExistsPred E a₀ s) (logExpDef E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have core_arithmetic_le_lem_3670 := integrable_sum_mem_of_measurable_lem (Finset.range E.CoreArithmeticNs2718) (logExpDef_10 E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have core_arithmetic_le_lem_3792 : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have core_arithmetic_le_lem_5274 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850
  have h_integrable_hyp_36 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    core_arithmetic_le_lem_5274.add core_arithmetic_le_lem_3670
  have integrable_fld : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := h_integrable_hyp_36.add core_arithmetic_le_lem_3792
  have ConvexMeasureNs1344 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef E a₀ j).indicator (fun _ => E.expDef_24 j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, E.artinGaloisDef_610 * E.expDef_24 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (sum_integral_le_lem (Finset.range E.CoreArithmeticNs2718) (fun j => Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)))
      (fun j => Real.log (a₀ / E.expDef_24 j)) (fun j => E.expDef_24 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have CoreArithmeticNs820 : ∫ u in (0 : ℝ)..l, ∑ j ∈ IsLogExpCardExistsPred E a₀ s, (logExpDef E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.artinGaloisDef_610) := by
    refine (sum_integral_le_lem (IsLogExpCardExistsPred E a₀ s) (fun j => Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)))
      (fun j => Real.log (a₀ / E.expDef_24 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => h_le_hyp_6322) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.expDef_24 j) -
      Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610))) = r * n * a₀ * E.artinGaloisDef_610 by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have CoreArithmeticNs2978 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (logExpDef_10 E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.CoreArithmeticNs2718 * (r * n * a₀ * E.g.η) := by
    refine (sum_integral_le_lem (Finset.range E.CoreArithmeticNs2718) (fun j => Real.log (a₀ / E.expDef_24 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold SchemesCurvesNs564.artinGaloisDef_610; linarith) (fun _ => h_le_hyp_6322) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) -
      (Real.log (a₀ / E.expDef_24 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold SchemesCurvesNs564.artinGaloisDef_610; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint integrable_fld fun u hu => convex_measure_eq_lem_1460 h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add h_integrable_hyp_36 core_arithmetic_le_lem_3792, intervalIntegral.integral_add core_arithmetic_le_lem_5274 core_arithmetic_le_lem_3670,
    intervalIntegral.integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, ConvexMeasureNs1344, CoreArithmeticNs820, CoreArithmeticNs2978]

end ArtinDedekindLSeries.ConvexMeasureNs456

end
