module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs606

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section FilteredRingGrading

variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem core_arithmetic_eq_lem_7236 (x y : FilteredRingGrading L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem convex_measure_eq_lem_718 (x y : FilteredRingGrading L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [FilteredRingGrading.convex_measure_prop_lem_1492 x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' prop_fld_290 => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [FilteredRingGrading.convex_measure_prop_lem_1492]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have prop_fld_290 : (c'' : ℝ) < (⌈c⌉ : ℤ) := prop_fld_290
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with h_step_hyp_8686
      have h_lt_hyp_1382 : c' < c := by rw [h_step_hyp_8686]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [h_step_hyp_8686]; linarith
        · rw [h_step_hyp_8686]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, prop_fld_290.le⟩
      have f1 := core_arithmetic_eq_lem_7236 x y hx hy c''
      have f2 := core_arithmetic_eq_lem_7236 x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, FilteredRingGrading.convex_measure_prop_lem_1492]
      exact iInf₂_le c' h_lt_hyp_1382
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end FilteredRingGrading

variable {K : Type} [Field K] {M : ConvexMeasureNs826 K}

theorem core_arithmetic_prop_lem_2384 {x y : M.F} {R R' : ℕ} (hx : ConvexMeasureNs2026.ConvexMeasureNs836 x R) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R') :
    ConvexMeasureNs2026.ConvexMeasureNs836 (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, h_eq_hyp_7082⟩ := hy
  refine ⟨convex_measure_eq_lem_718 x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have prop_fld_290 : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at prop_fld_290
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [FilteredRingGrading.convex_measure_prop_lem_1492]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have h_eq_hyp_4868 : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← h_eq_hyp_7082]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := h_eq_hyp_4868
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have h_eq_hyp_4868 : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := h_eq_hyp_4868
      exact_mod_cast this

end ArtinDedekindLSeries.ConvexMeasureNs606
