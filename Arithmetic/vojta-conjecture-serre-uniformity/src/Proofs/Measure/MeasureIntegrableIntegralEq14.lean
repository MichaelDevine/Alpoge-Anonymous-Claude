module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L] {x : aux_sym_6440 L}

theorem aux_eq_lem_6874 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integralDef_6 χ (aux_sym_294 S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((aux_sym_294 S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [aux_eq_lem_12890 S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [aux_eq_lem_7326 S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((aux_sym_294 S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [aux_eq_lem_13615 S ha, sub_self]
  rw [integralDef_6, pos, neg]
  simp

theorem aux_eq_lem_13976 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : aux_sym_6440 L) : integralDef_6 χ (aux_decl_211 f aux_sym_6589 ht x) = integralDef_6 (fun S => χ (f S)) x := by
  simp only [integralDef_6, aux_sym_824, ht]

theorem aux_lem_33178 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (aux_decl_211 f aux_sym_6589 ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrable_of_measure_lem_2 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => indicator_of_notMem (fun h => hS h.symm) _) (by simp),
      indicator_of_mem (by exact rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrable_lem_49 {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  refine (integrable_of_measure_lem_2 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrable_lem_4 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  refine (integrable_of_measure_lem_2 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem aux_eq_lem_1864 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integralDef_6 (fun S => χ S - ψ S) x = integralDef_6 χ x - integralDef_6 ψ x := by
  simp only [integralDef_6, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrable_lem_49 hx h₀) (integrable_lem_49 hx h₀'),
    integral_sub (integrable_lem_4 hx χ) (integrable_lem_4 hx ψ)]
  ring

theorem sum_eq_of_finset_lem_139 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integralDef_6 (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integralDef_6 (χ i) x := by
  simp only [integralDef_6, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrable_lem_49 hx (h₀ i),
    integral_finsetSum _ fun i _ => integrable_lem_4 hx (χ i)]

theorem integral_eq_lem_62 {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : integralDef_6 χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_lem_55 hx χ h₀ h₁), compl_Ioi, integralDef_6]
  simp only [h₁, sub_zero]

theorem aux_le_lem_795 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integralDef_6 χ x ≤ integralDef_6 ψ x := by
  rw [← sub_nonneg, ← aux_eq_lem_1864 hx h₀' h₀, integral_eq_lem_62 hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end aux_sym_6440
end aux_sym_4249
