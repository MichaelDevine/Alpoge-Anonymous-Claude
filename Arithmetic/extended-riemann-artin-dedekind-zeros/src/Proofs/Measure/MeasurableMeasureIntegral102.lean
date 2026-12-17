module
public import Proofs.Galois.GaloisNumberFieldAlgHom17
public import Proofs.Measure.MeasurableMeasureIntegrable76

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.MeasurableMeasureNs25

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def expLogDef (E : AuxNs3964 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233))) (Real.log (a₀ / E.expDef_32 j))

def expLogDef_8 (E : AuxNs3964 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.expDef_32 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)))

open Classical in
def expLogFinsetDef_2 (E : AuxNs3964 L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.aux_sym_7328).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_32 j)

theorem card_le_of_finset_lem_8 (E : AuxNs3964 L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (expLogFinsetDef_2 E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ≤ v ∧ v ≤ Real.log (a₀ / E.expDef_32 j) then hj.choose else 0)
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
    exact AuxNs5117.eq_of_exp_log_lem E ha s1.1 s1.2 s2.1 s2.2

theorem measure_of_measurable_lem_6 {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem measure_indicator_mem_of_measurable_lem {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine measure_of_measurable_lem_6 (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem integral_indicator_le_lem {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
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

theorem integral_indicator_le_of_finset_lem {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => measure_of_measurable_lem_6 (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => integral_indicator_le_lem hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem aux_lem_6050 {E : AuxNs3964 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.AlgHomExpLogStruct a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.fld_1948
  have aux_sym_706 : 0 ≤ S k τ u := h.nonneg k τ u
  have aux_sym_875 : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := aux_sym_1930.trans hnr
  have h_step_1004 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg aux_sym_706 (sub_nonneg.2 this)]
  have h_step_27410 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left aux_sym_875 hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have hη := E.g.fld_2681
  have hβ := E.g.fld_2271
  have aux_sym_6910 : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have h_step_22730 : 0 ≤ r * n * a₀ := by positivity
  have aux_sym_8976 : ∀ j, 0 < E.expDef_32 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.expDef_32 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast AuxNs3964.aux_lem_8200 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (aux_sym_8976 j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have aux_sym_1183 : 0 ≤ ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_step_22730) _
  have aux_sym_6445 : 0 ≤ ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => h_step_22730) _
  have aux_sym_3388 : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_step_27410 he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨h_step_27247, h_step_37840⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have h_step_21050 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have h_step_11020 : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.expDef_32 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    AuxNs5117.log_eq_lem_23 E ha
  have hlo : ∀ j, Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.auxDef_5233 := AuxNs5117.exp_log_lem_5 E ha
  have h_step_27957 : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := h_step_27957 ▸ Real.log_lt_log hβ h_step_27247
  have h3 : a₀ * Real.exp (-u) ≤ E.expDef_32 E.aux_sym_7328 := h_step_37840.trans (AuxNs5117.aux_le_lem_9182 E (Nat.sub_le _ _))
  have h5 : Real.log (E.expDef_32 E.aux_sym_7328) = Real.log E.g.β + E.aux_sym_7328 * E.N₁ * E.g.η := by
    unfold AuxNs3964.expDef_32
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.aux_sym_7328 * E.N₁ * E.g.η := h_step_27957 ▸ h5 ▸ Real.log_le_log hμ0 h3
  have aux_sym_9449 : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) aux_sym_6910
  have aux_sym_9582 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.aux_sym_7328 := by
    rw [div_le_iff₀ aux_sym_6910]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 aux_sym_9449).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have h_step_15035 : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one aux_sym_9449.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have aux_sym_3332 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have h_step_39851 : j < E.aux_sym_7328 := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.aux_sym_7328 := Nat.ceil_le.2 aux_sym_9582
    omega
  have hu1 : u < Real.log (a₀ / E.expDef_32 j) := by
    have := (lt_div_iff₀ aux_sym_6910).1 h_step_15035
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.expDef_32 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ aux_sym_6910).1 aux_sym_3332
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ≤ u
  · have hPc : u ∈ expLogDef E a₀ j := ⟨hlj, hu1⟩
    have h_step_35814 := aux_sym_8976 j
    have h_step_51017 : E.expDef_32 j < a₀ * Real.exp (-u) := by
      have aux_sym_10106 := (Real.lt_log_iff_exp_lt (div_pos ha h_step_35814)).1 hu1
      rw [lt_div_iff₀ h_step_35814] at aux_sym_10106
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have h_step_4110 : a₀ * Real.exp (-u) ≤ E.expDef_32 j * Real.exp E.auxDef_5233 := by
      have aux_sym_10106 := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at aux_sym_10106
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have h_step_1405 : a₀ * Real.exp (-u) ∈ E.aux_sym_3794 j := by
      rw [AuxNs5117.aux_eq_lem_14158 E j]
      exact ⟨h_step_51017, h_step_4110⟩
    by_cases hb : j ∈ expLogFinsetDef_2 E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (expLogDef E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => h_step_22730) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have aux_sym_6589 : ∀ v ∈ s, v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 h_step_39851, v, hvs, hc.1, hc.2⟩)
      have hconst := AuxNs5117.log_eq_of_exp_finset_lem E ha (hs k) aux_sym_6589 h_step_1405
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        AuxNs5117.log_eq_of_alg_hom_lem_2 (fun τ' u' => h.nat k τ' u') h_step_1405 hconst
      rw [h_step_11020] at hF
      have hlen0 : 0 ≤ E.auxDef_5233 := by unfold AuxNs3964.auxDef_5233; exact mul_nonneg (by linarith) hη.le
      have h_step_17770 : E.auxDef_5233 ≤ (E.N₁ : ℝ) * E.g.η := by unfold AuxNs3964.auxDef_5233; linarith
      have aux_sym_3898 : a₀ * Real.exp (-u) - E.expDef_32 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.expDef_32 j := div_pos hμ0 h_step_35814
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.expDef_32 j) ≤ E.auxDef_5233 := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ h_step_35814]
          linarith
        rw [inv_div] at g1
        have aux_sym_8244 : a₀ * Real.exp (-u) - E.expDef_32 j = a₀ * Real.exp (-u) * (1 - E.expDef_32 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [aux_sym_8244]
        calc a₀ * Real.exp (-u) * (1 - E.expDef_32 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.auxDef_5233 :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul h_step_21050 h_step_17770 hlen0 ha.le
      have h_step_21241 : E.expDef_32 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ =>
          E.expDef_32 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (expLogDef E a₀ j').indicator (fun _ => E.expDef_32 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 h_step_39851)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at h_step_21241
      have h_step_256 : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.expDef_32 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.expDef_32 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have h_step_42554 : (a₀ * Real.exp (-u) - E.expDef_32 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul aux_sym_3898 h_step_27410 h_step_1004 (by positivity)
      have h_step_11541 : E.expDef_32 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.expDef_32 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) h_step_35814.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ expLogDef_8 E a₀ j := by
      simp only [expLogDef_8, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (expLogDef_8 E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => h_step_22730) _) (Finset.mem_range.2 h_step_39851)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem aux_le_lem_5037 {E : AuxNs3964 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.AlgHomExpLogStruct a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.aux_sym_7328, E.auxDef_5233 * E.expDef_32 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.auxDef_5233 + E.aux_sym_7328 * E.g.η) := by
  classical
  obtain ⟨s, h_step_19081, hs⟩ := h.aux_sym_2134 τ
  have ha := h.fld_1948
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := aux_sym_1930.trans hnr
  have h_step_22730 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have hη := E.g.fld_2681
  have hlen0 : 0 ≤ E.auxDef_5233 := by unfold AuxNs3964.auxDef_5233; exact mul_nonneg (by linarith) hη.le
  have hB : ((expLogFinsetDef_2 E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (card_le_of_finset_lem_8 E ha s).trans h_step_19081
  have hlo : ∀ j, Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) = Real.log (a₀ / E.expDef_32 j) - E.auxDef_5233 := by
    intro j
    rw [AuxNs5117.exp_log_lem_5 E ha, AuxNs5117.log_eq_lem_23 E ha]
  have hψ : ∀ j, 0 ≤ E.expDef_32 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast AuxNs3964.aux_lem_8200 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.fld_2271 (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine measure_of_measurable_lem_6 (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have aux_sym_706 : 0 ≤ S k τ u := h.nonneg k τ u
    have aux_sym_875 : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have h_step_1004 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg aux_sym_706 (sub_nonneg.2 this)]
    have h_step_27410 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left aux_sym_875 hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_step_27410 he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have aux_sym_7635 := measure_indicator_mem_of_measurable_lem (Finset.range E.aux_sym_7328) (expLogDef E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.expDef_32 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have aux_sym_4725 := measure_indicator_mem_of_measurable_lem (expLogFinsetDef_2 E a₀ s) (expLogDef E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have aux_sym_5959 := measure_indicator_mem_of_measurable_lem (Finset.range E.aux_sym_7328) (expLogDef_8 E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have aux_sym_6145 : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have aux_sym_8488 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := aux_sym_7635.add aux_sym_4725
  have h_step_13462 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    aux_sym_8488.add aux_sym_5959
  have h_step_20909 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := h_step_13462.add aux_sym_6145
  have aux_sym_6704 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef E a₀ j).indicator (fun _ => E.expDef_32 j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.aux_sym_7328, E.auxDef_5233 * E.expDef_32 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (integral_indicator_le_of_finset_lem (Finset.range E.aux_sym_7328) (fun j => Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)))
      (fun j => Real.log (a₀ / E.expDef_32 j)) (fun j => E.expDef_32 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have aux_sym_2033 : ∫ u in (0 : ℝ)..l, ∑ j ∈ expLogFinsetDef_2 E a₀ s, (expLogDef E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.auxDef_5233) := by
    refine (integral_indicator_le_of_finset_lem (expLogFinsetDef_2 E a₀ s) (fun j => Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)))
      (fun j => Real.log (a₀ / E.expDef_32 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => h_step_22730) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.expDef_32 j) -
      Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233))) = r * n * a₀ * E.auxDef_5233 by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have aux_sym_8014 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.aux_sym_7328, (expLogDef_8 E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.aux_sym_7328 * (r * n * a₀ * E.g.η) := by
    refine (integral_indicator_le_of_finset_lem (Finset.range E.aux_sym_7328) (fun j => Real.log (a₀ / E.expDef_32 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold AuxNs3964.auxDef_5233; linarith) (fun _ => h_step_22730) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) -
      (Real.log (a₀ / E.expDef_32 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold AuxNs3964.auxDef_5233; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint h_step_20909 fun u hu => aux_lem_6050 h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add h_step_13462 aux_sym_6145, intervalIntegral.integral_add aux_sym_8488 aux_sym_5959,
    intervalIntegral.integral_add aux_sym_7635 aux_sym_4725, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, aux_sym_6704, aux_sym_2033, aux_sym_8014]

end aux_sym_10207.MeasurableMeasureNs25

end
