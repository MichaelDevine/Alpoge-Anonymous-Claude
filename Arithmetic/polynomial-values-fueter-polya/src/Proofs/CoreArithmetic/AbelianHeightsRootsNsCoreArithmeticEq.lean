module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField IsDedekindDomain Real Module

theorem core_arithmetic_eq_lem_19354 : IsAbelianHeightsEqPred426 := by
  intro h_step_hyp_26900 h_step_hyp_6654 L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := h_step_hyp_6654 L k ρ x (IsPrimeSpectrumAbsExistsPred8 ρ x \ (IsPrimeSpectrumAbsExistsPred6 ρ ∪ IsPrimeSpectrumAbsExistsPred8 ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v core_arithmetic_eq_lem_15176 m hm => h_step_hyp_26900 L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => core_arithmetic_eq_lem_15176.2 (Or.inl hb)) (fun hm₀ => core_arithmetic_eq_lem_15176.2 (Or.inr hm₀)) core_arithmetic_eq_lem_15176.1 m hm)
  rw [sumPrimeSpectrumDef_2, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end Arithmetic2.AbelianHeightsRootsNs
