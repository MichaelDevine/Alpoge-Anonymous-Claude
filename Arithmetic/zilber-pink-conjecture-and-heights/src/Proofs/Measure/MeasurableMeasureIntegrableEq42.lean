module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {x : aux_sym_6440 L}

theorem aux_eq_lem_6874 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integralDef_6 χ (aux_sym_294 S) = χ S := by
  have e1 : EqOn (fun a => χ ((aux_sym_294 S).step a)) ((Ioc 0 1).indicator fun _ => χ S) (Ioi 0) :=
    fun a (ha : 0 < a) => by by_cases h : a ≤ 1 <;> simp [aux_sym_4019, indicator, ha, ha.not_ge, h, h₀]
  have e2 : ∫ a in Iic (0:ℝ), (χ ((aux_sym_294 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [aux_eq_lem_13615 S ha, sub_self]
  rw [integralDef_6, e2, setIntegral_congr_fun measurableSet_Ioi e1,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  simp

theorem aux_eq_lem_13976 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (χ : L' → ℝ) (x : aux_sym_6440 L) :
    integralDef_6 χ (aux_decl_211 f aux_sym_6589 ht x) = integralDef_6 (fun S => χ (f S)) x := by
  simp only [integralDef_6, aux_sym_824, ht]

theorem aux_lem_33178 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (hx : (range x.step).Finite) : (range (aux_decl_211 f aux_sym_6589 ht x).step).Finite :=
  (hx.image f).subset <| range_subset_iff.2 fun a =>
    ⟨_, mem_range_self a, (aux_sym_824 f aux_sym_6589 ht x a).symm⟩

variable (hx : (range x.step).Finite)
include hx

private theorem measurable_lem_58 (χ : L → ℝ) : Measurable fun a => χ (x.step a) := by
  intro t _
  have e : (fun a => χ (x.step a)) ⁻¹' t = ⋃ v ∈ {v ∈ range x.step | χ v ∈ t}, x.step ⁻¹' {v} := by
    ext a
    simp
  exact e ▸ (hx.subset (sep_subset _ _)).measurableSet_biUnion fun v _ =>
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_of_measure_lem_2 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  obtain ⟨M, hM⟩ := (hx.image fun v => ‖χ v‖).bddAbove
  exact Measure.integrableOn_of_bounded hs (measurable_lem_58 hx χ).aestronglyMeasurable
    (M := M) (Eventually.of_forall fun a => hM ⟨_, mem_range_self a, rfl⟩)

theorem integrable_lem_49 {χ : L → ℝ} (h₀ : χ ⊥ = 0) :
    IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  exact (integrable_of_measure_lem_2 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne)
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun a ⟨ha, h⟩ => by
      rw [hR.high a (not_le.1 fun h' => h ⟨ha, h'⟩), h₀]

theorem integrable_lem_4 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  exact (integrable_of_measure_lem_2 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R:ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ⟨ha, h⟩ => by
      rw [hR.low a (not_lt.1 fun h' => h ⟨h', ha⟩), sub_self]

private theorem aux_eq_lem_12095 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_6 (fun S => χ S + ψ S) x = integralDef_6 χ x + integralDef_6 ψ x := by
  simp only [integralDef_6, add_sub_add_comm]
  rw [integral_add (integrable_lem_49 hx h₀) (integrable_lem_49 hx h₀'),
    integral_add (integrable_lem_4 hx χ) (integrable_lem_4 hx ψ)]
  ring

theorem aux_eq_lem_1864 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_6 (fun S => χ S - ψ S) x = integralDef_6 χ x - integralDef_6 ψ x := by
  rw [eq_sub_iff_add_eq, ← aux_eq_lem_12095 hx (by simp [h₀, h₀']) h₀']
  simp

theorem sum_eq_of_finset_lem_139 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integralDef_6 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integralDef_6 (χ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integralDef_6]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact aux_eq_lem_12095 hx (h₀ i) (by simp [h₀])

theorem integral_eq_lem_62 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    integralDef_6 χ x = ∫ a, χ (x.step a) := by
  simp only [integralDef_6, h₁, sub_zero]
  rw [add_comm]
  exact intervalIntegral.integral_Iic_add_Ioi (by simpa [h₁] using integrable_lem_4 hx χ)
    (integrable_lem_49 hx h₀)

theorem aux_le_lem_795 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integralDef_6 χ x ≤ integralDef_6 ψ x := by
  simp only [integralDef_6, ← h₁]
  exact add_le_add
    (setIntegral_mono (integrable_lem_49 hx h₀) (integrable_lem_49 hx h₀') le)
    (setIntegral_mono (integrable_lem_4 hx χ) (h₁ ▸ integrable_lem_4 hx ψ)
      fun a => sub_le_sub_right (le a) _)

end aux_sym_6440
end aux_sym_4249
