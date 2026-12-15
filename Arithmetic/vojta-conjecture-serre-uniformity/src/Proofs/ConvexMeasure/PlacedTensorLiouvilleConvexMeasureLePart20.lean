module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L}

theorem convex_measure_le_lem_1768 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integralDef_30 χ (propIndicator S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((propIndicator S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [convex_measure_eq_lem_5914 S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [convex_measure_lt_lem_182 S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((propIndicator S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [convex_measure_le_lem_3596 S ha, sub_self]
  rw [integralDef_30, pos, neg]
  simp

theorem convex_measure_eq_lem_6452 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : FilteredRingGrading L) : integralDef_30 χ (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) = integralDef_30 (fun S => χ (f S)) x := by
  simp only [integralDef_30, convex_measure_eq_lem_466, ht]

theorem convex_measure_finite_lem_18 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrable_eq_lem_40 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_eq_lem_116 {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hx
  refine (integrable_eq_lem_40 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrable_eq_lem_14 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := convex_measure_eq_lem_3892 hx
  refine (integrable_eq_lem_40 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem convex_measure_eq_lem_856 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_30 (fun S => χ S - ψ S) x = integralDef_30 χ x - integralDef_30 ψ x := by
  simp only [integralDef_30, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrable_eq_lem_116 hx h₀) (integrable_eq_lem_116 hx h₀'),
    integral_sub (integrable_eq_lem_14 hx χ) (integrable_eq_lem_14 hx ψ)]
  ring

theorem sum_mem_lem_1752 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integralDef_30 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integralDef_30 (χ i) x := by
  simp only [integralDef_30, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_eq_lem_116 hx (h₀ i),
    integral_finsetSum _ fun i _ => integrable_eq_lem_14 hx (χ i)]

theorem integral_eq_lem_228 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : integralDef_30 χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_eq_lem_136 hx χ h₀ h₁), compl_Ioi, integralDef_30]
  simp only [h₁, sub_zero]

theorem convex_measure_le_lem_340 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integralDef_30 χ x ≤ integralDef_30 ψ x := by
  rw [← sub_nonneg, ← convex_measure_eq_lem_856 hx h₀' h₀, integral_eq_lem_228 hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end FilteredRingGrading
end PlacedTensorLiouville
