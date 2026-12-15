module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CompMatrixEq1338

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs2152

open PlacedTensorLiouville

variable {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏)

theorem convex_measure_exists_lem_364 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.convex_measure_eq_lem_4362.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.convex_measure_eq_lem_4362.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem convex_measure_exists_lem_314 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.convex_measure_eq_lem_4362.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.convex_measure_eq_lem_4362.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem measurable_le_lem_2 (y : FilteredRingGrading 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.convex_measure_eq_lem_4362.anti hc.1
  have h2 : y.step z ≤ y.step c := y.convex_measure_eq_lem_4362.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem convex_measure_eq_of_measurable_lem_52 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have h_closed_hyp_32 : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [h_closed_hyp_32]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    measurable_le_lem_2 y S

theorem convex_measure_eq_of_integrable_lem_18 {y : FilteredRingGrading 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.toConvexMeasureNs1682.X}
    (hk : v.convex_measure_eq_lem_7024 k = 0) : Integrable fun β : ℝ => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 (y.step β)) k.pt.1 := by
  have core_arithmetic_exists_lem_758 : v.T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 k.pt.1 = 0 := hk
  have matrix_linear_eq_lem_2878 : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊤) k.pt.1 = 0 := by
    have h := Closed2.card_mem_lem_6 (T := v.T) (ι := Unit) k.pt.2
    rw [Closed2.matrix_mem_lem_262, core_arithmetic_exists_lem_758, mul_zero] at h
    rw [v.core_arithmetic_eq_lem_14748]
    exact h
  have h_lt_hyp_2132 : v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 ⊥) k.pt.1 = 0 := by
    rw [v.matrix_eq_lem_1346]
    exact Closed2.card_abs_eq_zero_lem_12 k.pt.2
  obtain ⟨a, ha⟩ := convex_measure_exists_lem_364 hy
  obtain ⟨b, hb⟩ := convex_measure_exists_lem_314 hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) k.pt.1|).bddAbove
  have hmeas := convex_measure_eq_of_measurable_lem_52 hy fun S => v.T.convexMeasureDef_562 (v.IsPolynomialRingsExistsPred102 S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), matrix_linear_eq_lem_2878, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), h_lt_hyp_2132, abs_zero]

end ArtinDedekindLSeries.ArtinGaloisNs748.ConvexMeasureNs2152

