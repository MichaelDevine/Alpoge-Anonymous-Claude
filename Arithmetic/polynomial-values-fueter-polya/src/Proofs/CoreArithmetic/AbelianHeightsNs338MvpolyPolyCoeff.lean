module
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
open Arithmetic2.TorusFourierNs28 Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace CoreArithmeticNs3396

private def mvpolyPolyCoeffDef_2 : Fin 4 → ℤ := Pi.single 0 1

private def coreArithmeticDef_756 : (Fin 4 → ℤ) → ℂ := fun x => if x = mvpolyPolyCoeffDef_2 then 1 else 0

private lemma core_arithmetic_mem_lem_266 : mvpolyPolyCoeffDef_2 ∈ coreArithmeticDef_496 4 1 := by
  simp [coreArithmeticDef_496, coreArithmeticDef_812, mvpolyPolyCoeffDef_2, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma core_arithmetic_eq_lem_16000 : normSumDef_2 4 1 coreArithmeticDef_756 = 1 := by
  unfold normSumDef_2
  rw [Finset.sum_eq_single_of_mem mvpolyPolyCoeffDef_2 core_arithmetic_mem_lem_266]
  · simp [coreArithmeticDef_756]
  · intro x _ hx
    simp [coreArithmeticDef_756, hx]

private lemma norm_eq_zero_lem_46 : derivIntegralDef 4 1 coreArithmeticDef_756 = 1 := by
  unfold derivIntegralDef coreArithmeticDef_2580
  have h0 : ∀ x, x ≠ mvpolyPolyCoeffDef_2 → ‖coreArithmeticDef_756 x‖ = 0 := fun x hx => by simp [coreArithmeticDef_756, hx]
  rw [Finset.sum_eq_single_of_mem mvpolyPolyCoeffDef_2 core_arithmetic_mem_lem_266 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvpolyPolyCoeffDef_2 core_arithmetic_mem_lem_266 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvpolyPolyCoeffDef_2 core_arithmetic_mem_lem_266 (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvpolyPolyCoeffDef_2 core_arithmetic_mem_lem_266 (fun x _ hx => by simp [h0 x hx])]
  simp [coreArithmeticDef_756]

end CoreArithmeticNs3396

open CoreArithmeticNs3396 in
theorem core_arithmetic_eq_lem_21640 : CoreArithmeticNs3396 := by
  intro K hK ε hε
  have h := hK ε hε 1 coreArithmeticDef_756 le_rfl
  rw [norm_eq_zero_lem_46, core_arithmetic_eq_lem_16000] at h
  norm_num at h
  linarith

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
