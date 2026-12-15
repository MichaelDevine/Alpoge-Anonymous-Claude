module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L}

theorem convex_measure_le_lem_1768 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integralDef_30 χ (propIndicator S) = χ S := by
  have e1 : EqOn (fun a => χ ((propIndicator S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [convex_measure_le_lem_1502, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((propIndicator S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [convex_measure_le_lem_3596 S ha, sub_self]
  rw [integralDef_30, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem convex_measure_eq_lem_6452 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : FilteredRingGrading L) :
    integralDef_30 χ (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = integralDef_30 (fun S => χ (f S)) x := by
  simp only [integralDef_30, convex_measure_eq_lem_466, ht]

theorem convex_measure_finite_lem_18 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (convex_measure_eq_lem_466 f core_arithmetic_eq_lem_15176 ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem convex_measure_eq_of_measurable_lem_52 (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_eq_lem_40 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (convex_measure_eq_of_measurable_lem_52 hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem integrable_eq_lem_116 {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hx
  exact (integrable_eq_lem_40 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem integrable_eq_lem_14 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hx
  exact (integrable_eq_lem_40 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem convex_measure_eq_lem_5508 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_30 (fun S => χ S + ψ S) x = integralDef_30 χ x + integralDef_30 ψ x := by
  simp only [integralDef_30, add_sub_add_comm]
  rw [integral_add (integrable_eq_lem_116 hx h₀) (integrable_eq_lem_116 hx h₀'),
    integral_add (integrable_eq_lem_14 hx χ) (integrable_eq_lem_14 hx ψ)]
  ring

theorem convex_measure_eq_lem_856 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_30 (fun S => χ S - ψ S) x = integralDef_30 χ x - integralDef_30 ψ x := by
  rw [eq_sub_iff_add_eq, ← convex_measure_eq_lem_5508 hx (by simp [h₀, h₀']) h₀']
  simp

theorem sum_mem_lem_1752 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integralDef_30 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integralDef_30 (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integralDef_30]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact convex_measure_eq_lem_5508 hx (h₀ i) (by simp [h₀])

theorem integral_eq_lem_228 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    integralDef_30 χ x = ∫ a, χ (x.step a) := by
  simp only [integralDef_30, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrable_eq_lem_14 hx χ)
    (integrable_eq_lem_116 hx h₀)

theorem convex_measure_le_lem_340 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integralDef_30 χ x ≤ integralDef_30 ψ x := by
  simp only [integralDef_30, ← h₁]
  exact add_le_add
    (setIntegral_mono (integrable_eq_lem_116 hx h₀) (integrable_eq_lem_116 hx h₀') le)
    (setIntegral_mono (integrable_eq_lem_14 hx χ) (h₁ ▸ integrable_eq_lem_14 hx ψ)
      fun a => sub_le_sub_right (le a) _)

end FilteredRingGrading
end PlacedTensorLiouville
