import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceNs156

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {g k d : ℕ}

def idealIdealSchemeDef_32 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem core_arithmetic_eq_lem_21502 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← core_arithmetic_eq_lem_13494, map_mul, AlgEquiv.commutes, core_arithmetic_eq_lem_13494]

def IsCoreArithmeticExistsPred410 {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem core_arithmetic_eq_lem_3696 (cl : LinearRecurrenceNs64) {C C' : CoreArithmeticNs2430 ℂ g} (hC' : C'.CoreArithmeticModelNs) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.MatrixLinearNs62 C' μ Φ) {φ : C.ring} (hφ : CoreArithmeticEchelonNs2 k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (idealIdealSchemeDef_32 Φ μ k φ.1) ∧ IsCoreArithmeticExistsPred410 h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • IsCoreArithmeticExistsPred410 h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have core_arithmetic_eq_lem_15176 : ((μ : ℂ) ^ k • IsCoreArithmeticExistsPred410 h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := core_arithmetic_mem_lem_12 _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • IsCoreArithmeticExistsPred410 h φ).2 k (core_arithmetic_eq_lem_15176 ▸ CoreArithmeticEchelonNs4.smul _ h₁)
  rw [h₃, core_arithmetic_eq_lem_15176, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, idealIdealSchemeDef_32]

theorem core_arithmetic_iff_lem_552 {C C' : CoreArithmeticNs2430 ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (IsCoreArithmeticExistsPred410 h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem LinearRecurrenceNs156.core_arithmetic_prop_lem_1360 (cl : LinearRecurrenceNs64) (sc : MatrixLinearNs2736) {C C' : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (hC' : C'.CoreArithmeticModelNs)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.MatrixLinearNs62 C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : Plane k d} (hu : LinearRecurrenceNs156 C' (idealIdealSchemeDef_32 Φ μ k (shift C k a))
      (idealIdealSchemeDef_32 Φ μ (k + 1) (shift C (k + 1) a')) u) : LinearRecurrenceNs156 C a a' (u.tensorLiouvilleDef_6 (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have h_measurable_hyp_72 : CoreArithmeticEchelonNs2 k φ.1 := hφ ▸ (cl.log_sum_ne_zero_lem hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : CoreArithmeticEchelonNs2 (k + 1) f.1 := hf ▸ (cl.log_sum_ne_zero_lem hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', h_step_hyp_38766⟩ := core_arithmetic_eq_lem_3696 cl hC' h h_measurable_hyp_72
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := core_arithmetic_eq_lem_3696 cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (IsCoreArithmeticExistsPred410 h) φ f φ' f' h_measurable_hyp_72 hfm h_step_hyp_38766 coreArithmeticDef_570
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem cont_eq_of_coeff_lem {O : Set ℂ} {C : ℂ → CoreArithmeticNs2430 ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => idealIdealSchemeDef_32 (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [idealIdealSchemeDef_32, shift, map_add, map_sum, core_arithmetic_eq_lem_21502, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
