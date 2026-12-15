module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs30

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ArtinDedekindLSeries.ConvexMeasureNs1634

open SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsLogLtPred4 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def logExpDef_2 (E : SchemesCurvesNs564 L) (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : SchemesCurvesNs564.ArtinGaloisNs950 L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j)⌋₊

section Local

variable (E : SchemesCurvesNs564 L)

theorem exp_mem_lem_4 (j : ℕ) : E.expDef_24 j * Real.exp E.artinGaloisDef_610 ∈ E.artinGaloisDef_566 j := by
  have hN := E.prop_fld_1156
  have h2 : 2 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  have hmem : (j + 1) * E.N₁ - 2 ∈ E.card_le_lem_4 j := by
    rw [card_le_lem_4, Finset.mem_Ico, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    generalize j * E.N₁ = a at *
    omega
  refine Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩
  have ht : (((j + 1) * E.N₁ - 2 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 2 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have htop : E.expDef_24 j * Real.exp E.artinGaloisDef_610 =
      E.g.β * Real.exp (((j : ℝ) * E.N₁ + E.N₁ - 2 + 1) * E.g.η) := by
    simp only [expDef_24, artinGaloisDef_610]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  show _ ∈ Set.Ioc _ _
  rw [htop, ht, Set.mem_Ioc]
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) E.g.val_fld_5168, le_rfl⟩
  nlinarith [E.g.val_fld_6058]

theorem log_exp_eq_lem_6 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.artinGaloisDef_610 := by
  have hβ := E.g.val_fld_5168
  have h1 : 0 < E.g.β * Real.exp (j * E.N₁ * E.g.η) := mul_pos hβ (Real.exp_pos _)
  simp only [expDef_24]
  rw [Real.log_div ha.ne' (mul_pos h1 (Real.exp_pos _)).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem exp_le_lem_212 {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j) :
    E.expDef_24 j < μ ∧ μ ≤ E.expDef_24 j * Real.exp E.artinGaloisDef_610 := by
  obtain ⟨t, ht, hμt⟩ := Set.mem_iUnion₂.1 hμ
  rw [card_le_lem_4, Finset.mem_Ico] at ht
  have h2n : t + 2 ≤ (j + 1) * E.N₁ := by
    have := ht.2
    generalize (j + 1) * E.N₁ = a at this ⊢
    omega
  have h1 : ((j * E.N₁ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : ((t + 2 : ℕ) : ℝ) ≤ ((j + 1) * E.N₁ : ℕ) := by exact_mod_cast h2n
  push_cast at h1 h2
  have hl : E.g.β * Real.exp (t * E.g.η) < μ := hμt.1
  have hr : μ ≤ E.g.β * Real.exp ((t + 1) * E.g.η) := hμt.2
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  constructor
  · refine lt_of_le_of_lt ?_ hl
    simp only [expDef_24]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le
  · refine hr.trans ?_
    simp only [expDef_24, artinGaloisDef_610]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem log_exp_le_lem_72 {a₀ : ℝ} (ha : 0 < a₀) {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j) :
    Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ Real.log (a₀ / μ) ∧
      Real.log (a₀ / μ) ≤ Real.log (a₀ / E.expDef_24 j) := by
  obtain ⟨h1, h2⟩ := ConvexMeasureNs1634.exp_le_lem_212 E hμ
  have hl : 0 < E.expDef_24 j := mul_pos E.g.val_fld_5168 (Real.exp_pos _)
  have hμ0 : 0 < μ := hl.trans h1
  exact ⟨Real.log_le_log (div_pos ha (hμ0.trans_le h2)) (div_le_div_of_nonneg_left ha.le hμ0 h2),
    Real.log_le_log (div_pos ha hμ0) (div_le_div_of_nonneg_left ha.le hl h1.le)⟩


theorem exp_mono_eq_lem_2 (j : ℕ) : E.artinGaloisDef_566 j = Set.Ioc (E.expDef_24 j) (E.expDef_24 j * Real.exp E.artinGaloisDef_610) := by
  have hf : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
      E.g.val_fld_6058.le)) E.g.val_fld_5168.le
  have key := hf.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have e1 : E.artinGaloisDef_566 j = ⋃ i ∈ Set.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1),
      Set.Ioc ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) i)
        ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) (Order.succ i)) := by
    ext μ
    simp [artinGaloisDef_566, card_le_lem_4, AnalyticZeroFree.CoreArithmeticNs2422.absDef_114, Order.succ_eq_add_one]
  have h1 : 1 ≤ (j + 1) * E.N₁ :=
    le_trans (by norm_num) (le_trans E.prop_fld_1156 (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))
  have c2 : (((j + 1) * E.N₁ - 1 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, key]
  simp only [expDef_24, artinGaloisDef_610, c2, Nat.cast_mul]
  congr 1
  rw [mul_assoc E.g.β, ← Real.exp_add]
  congr 2
  ring

theorem measurable_eq_lem_42 (j : ℕ) : MeasurableSet (E.artinGaloisDef_566 j) := by
  rw [exp_mono_eq_lem_2]; exact measurableSet_Ioc

theorem exp_le_lem_588 {i j : ℕ} (h : i ≤ j) : E.expDef_24 i ≤ E.expDef_24 j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)) E.g.val_fld_6058.le)) E.g.val_fld_5168.le

theorem convex_measure_eq_lem_1324 {j j' : ℕ} {μ : ℝ} (h1 : μ ∈ E.artinGaloisDef_566 j) (h2 : μ ∈ E.artinGaloisDef_566 j') : j = j' := by
  rw [exp_mono_eq_lem_2] at h1 h2
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have key : ∀ i i', i < i' → E.expDef_24 i * Real.exp E.artinGaloisDef_610 < E.expDef_24 i' := by
    intro i i' hii
    have : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast hii
    simp only [expDef_24, artinGaloisDef_610]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.1.trans_le h1.2) (not_lt.2 (key j j' h).le)
  · exact h
  · exact absurd (h1.1.trans_le h2.2) (not_lt.2 (key j' j h).le)

theorem convex_measure_subset_lem_10 {j : ℕ} (hj : j < E.CoreArithmeticNs2718) : E.artinGaloisDef_566 j ⊆ Set.Ioc E.g.β (E.expDef_24 E.CoreArithmeticNs2718) := by
  rw [exp_mono_eq_lem_2]
  intro μ hμ
  have hη := E.g.val_fld_6058
  have hβ := E.g.val_fld_5168
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have h_step_hyp_45132 : (j : ℝ) + 1 ≤ E.CoreArithmeticNs2718 := by exact_mod_cast hj
  constructor
  · refine lt_of_le_of_lt ?_ hμ.1
    simp only [expDef_24]
    exact le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hN) hη.le))
  · refine hμ.2.trans ?_
    simp only [expDef_24, artinGaloisDef_610]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h_step_hyp_45132) hN) hη.le]

theorem log_eq_lem_32 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / E.expDef_24 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η := by
  simp only [expDef_24]
  rw [Real.log_div ha.ne' (mul_pos E.g.val_fld_5168 (Real.exp_pos _)).ne',
    Real.log_mul E.g.val_fld_5168.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem convex_measure_eq_of_log_exp_lem {a₀ : ℝ} (ha : 0 < a₀) {j j' : ℕ} {v : ℝ}
    (h1 : Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ≤ v) (h2 : v ≤ Real.log (a₀ / E.expDef_24 j))
    (h_eq_hyp_8490 : Real.log (a₀ / (E.expDef_24 j' * Real.exp E.artinGaloisDef_610)) ≤ v) (h2' : v ≤ Real.log (a₀ / E.expDef_24 j')) :
    j = j' := by
  rw [ConvexMeasureNs1634.log_exp_eq_lem_6 E ha] at h1 h_eq_hyp_8490
  rw [ConvexMeasureNs1634.log_eq_lem_32 E ha] at h2 h2'
  have hη := E.g.val_fld_6058
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hL : E.artinGaloisDef_610 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  · exact h
  · exfalso
    have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]

theorem log_mem_of_exp_lem {a₀ : ℝ} (ha : 0 < a₀) {s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {j : ℕ}
    (core_arithmetic_eq_lem_15176 : ∀ v ∈ s, v < Real.log (a₀ / (E.expDef_24 j * Real.exp E.artinGaloisDef_610)) ∨ Real.log (a₀ / E.expDef_24 j) < v)
    {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j) :
    ∀ μ' ∈ E.artinGaloisDef_566 j, f (Real.log (a₀ / μ')) = f (Real.log (a₀ / μ)) := by
  intro μ' hμ'
  have WittSubspaceNs1172 := ConvexMeasureNs1634.log_exp_le_lem_72 E ha hμ
  have SchemesCurvesNs650 := ConvexMeasureNs1634.log_exp_le_lem_72 E ha hμ'
  apply hf
  intro v hvs
  rcases core_arithmetic_eq_lem_15176 v hvs with h1 | h1
  · exact Or.inl (lt_min (by linarith [SchemesCurvesNs650.1]) (by linarith [WittSubspaceNs1172.1]))
  · exact Or.inr (max_lt (by linarith [SchemesCurvesNs650.2]) (by linarith [WittSubspaceNs1172.2]))

theorem convex_measure_lt_lem_232 (f : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {j₀ : ℕ} (prop_fld_236 : j₀ < E.CoreArithmeticNs2718) {μ : ℝ}
    (hμ : μ ∈ E.artinGaloisDef_566 j₀) : (E.IsSubmoduleIffPred f τ d μ : ℝ) = if d < f τ j₀ then 1 else 0 := by
  unfold IsSubmoduleIffPred
  rw [Finset.sum_eq_single j₀]
  · by_cases hd : d < f τ j₀ <;> simp [hd, Set.indicator_apply, hμ]
  · intro j _ coeff_ne_zero_of_val_lem
    have : μ ∉ E.artinGaloisDef_566 j := fun h' => coeff_ne_zero_of_val_lem (ConvexMeasureNs1634.convex_measure_eq_lem_1324 E h' hμ)
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, this]
  · intro h'
    exact absurd (Finset.mem_range.2 prop_fld_236) h'

theorem convex_measure_eq_zero_lem_214 (f : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {μ : ℝ}
    (hμ : ∀ j < E.CoreArithmeticNs2718, μ ∉ E.artinGaloisDef_566 j) : (E.IsSubmoduleIffPred f τ d μ : ℝ) = 0 := by
  unfold IsSubmoduleIffPred
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, hμ j (Finset.mem_range.1 hj)]]
  simp

theorem sum_le_lem_54 (m M : ℕ) :
    ∑ d ∈ Finset.range m, (if (d : ℝ) < M then (1 : ℝ) else 0) ≤ M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun d : ℕ => (d : ℝ) < M) ⊆ Finset.range M := by
    intro d hd
    exact Finset.mem_range.2 (by exact_mod_cast (Finset.mem_filter.1 hd).2)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M).le

theorem integrable_eq_of_measurable_abs_lem {β X : ℝ} (hβ : 0 < β) {φ ψ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hφ1 : ∀ μ, |φ μ| ≤ 1) (h_step_hyp_23498 : ∀ μ, |ψ μ| ≤ 1) (hs : ∀ μ, φ μ ≠ 0 → β < μ ∧ μ ≤ X) :
    IntegrableOn (fun μ => φ μ * ψ μ / μ) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun μ => φ μ * ψ μ / μ) (volume.restrict (Set.Ioi 0)) :=
    ((hφ.aemeasurable.mul hψ.aemeasurable).div aemeasurable_id).aestronglyMeasurable
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => 1 / β) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
  by_cases hz : φ μ = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hβ).le) _
  · obtain ⟨hl, hr⟩ := hs μ hz
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hμ]
    calc |φ μ| * |ψ μ| / μ ≤ 1 / μ :=
          div_le_div_of_nonneg_right (by nlinarith [hφ1 μ, h_step_hyp_23498 μ, abs_nonneg (φ μ), abs_nonneg (ψ μ)]) hμ.le
      _ ≤ 1 / β := one_div_le_one_div_of_le hβ hl.le

theorem log_integral_eq_lem_12 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ μ in Set.Ioi 0, (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ = Real.log (b / a) := by
  have e : (fun μ : ℝ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) =
      (Set.Ioc a b).indicator (fun μ => μ⁻¹) := by
    ext μ
    by_cases hμ : μ ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, Pi.one_apply, one_mul, one_div]
    · rw [Set.indicator_apply, if_neg hμ, Set.indicator_apply, if_neg hμ, zero_mul, zero_div]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := by
    intro x hx
    exact ha.trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrable_eq_lem_92 {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun μ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) (Set.Ioi 0) :=
  integrable_eq_of_measurable_abs_lem (X := b) ha (measurable_one.indicator measurableSet_Ioc).aestronglyMeasurable
    aestronglyMeasurable_const
    (fun μ => by by_cases hμ : μ ∈ Set.Ioc a b <;> simp [Set.indicator_apply, hμ])
    (fun μ => by simp)
    (fun μ coeff_ne_zero_of_val_lem => by have := Set.mem_of_indicator_ne_zero coeff_ne_zero_of_val_lem; exact this)

theorem sum_integral_mem_of_integrable_lem_4 (m : ℕ) (a b : ConvexMeasureNs884 L)
    (prop_fld_1970 : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * a τ d μ / μ) (Set.Ioi 0))
    (h_ne_zero_hyp_1932 : ∀ τ d, IntegrableOn (fun μ => (b τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0))
    (hab : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0)) :
    artinGaloisDef_168 m a b = ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0, ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ := by
  unfold artinGaloisDef_168 sumDef_634 AnalyticZeroFree.sumIntegralDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun μ => ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ) = fun μ =>
      ((a τ d μ : ℝ) * a τ d μ / μ + (b τ d μ : ℝ) * b τ d μ / μ) - 2 * ((a τ d μ : ℝ) * b τ d μ / μ) from
    funext fun μ => by ring]
  rw [integral_sub, integral_add, integral_const_mul]
  all_goals first
    | exact (prop_fld_1970 τ d).add (h_ne_zero_hyp_1932 τ d)
    | exact (hab τ d).const_mul 2
    | exact prop_fld_1970 τ d
    | exact h_ne_zero_hyp_1932 τ d

end Local

theorem log_lt_lem_38 {a₀ : ℝ} {f : ℝ → ℝ} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (IsLogLtPred4 a₀ f d μ : ℝ) = if (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0 := by
  unfold IsLogLtPred4
  by_cases hd : (d : ℝ) < f (Real.log (a₀ / μ))
  · rw [if_pos ⟨hμ, hd⟩, if_pos hd, NNReal.coe_one]
  · rw [if_neg (fun h => hd h.2), if_neg hd, NNReal.coe_zero]

theorem log_le_lem_1530 {E : SchemesCurvesNs564 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j) : (logExpDef_2 E a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) := by
  unfold logExpDef_2
  have h0 : 0 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j) :=
    Real.sInf_nonneg (by rintro _ ⟨ν, _, rfl⟩; exact hf _ _)
  refine le_trans (Nat.floor_le h0) (csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩)
  rintro _ ⟨ν, _, rfl⟩
  exact hf _ _


theorem log_eq_lem_216 {E : SchemesCurvesNs564 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (log_height_abs_le_lem : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.artinGaloisDef_566 j)
    (hc : ∀ μ' ∈ E.artinGaloisDef_566 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (logExpDef_2 E a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) := by
  have h_step_hyp_6472 : (fun μ => f τ (Real.log (a₀ / μ))) '' E.artinGaloisDef_566 j = {f τ (Real.log (a₀ / μ))} := by
    ext x
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact hc μ' hμ'
    · rintro rfl
      exact ⟨μ, hμ, rfl⟩
  obtain ⟨m, hm⟩ := log_height_abs_le_lem τ (Real.log (a₀ / μ))
  unfold logExpDef_2
  rw [h_step_hyp_6472, csInf_singleton, hm, Nat.floor_natCast]

end ArtinDedekindLSeries.ConvexMeasureNs1634
