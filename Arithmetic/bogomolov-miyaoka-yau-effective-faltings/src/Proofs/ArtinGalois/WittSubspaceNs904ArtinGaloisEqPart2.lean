import Proofs.ArtinGalois.PolynomialRingsNs1900ArtinGalois2320
import Proofs.PolynomialRings.PolynomialRingsNs1900AuxArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs1900PolynomialRings1800

namespace Arithmetic2.WittSubspaceNs904

open Arithmetic2.V Arithmetic2.V.SchemeSetting PolynomialRingsNs1900

theorem artin_galois_eq_lem_7598 : IsCoreArithmeticEqPred2348 := by
  intro h_step_hyp_57816 h_step_hyp_61088 k K _ _ _ _ Y Δ p m τ f hF
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : power_2 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, power_2 k m τ (f i.succ) = g i • power_2 k m τ (f 0) := hgf
  set W : PluriForm k K p m := PiTensorProduct.tprod K fun _ => wedgeD k p τ with hW
  have deriv_coeff_nat_deg_le_lem_6 : ∀ y, power_2 k m τ y = y • W := fun _ => rfl
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := fun h => h0 (by rw [deriv_coeff_nat_deg_le_lem_6, h, smul_zero])
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := fun h => h0 (by rw [deriv_coeff_nat_deg_le_lem_6, h, zero_smul])
  have matrix_eq_lem_1888 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_prod_ne_zero_hyp_6)
  have hfne : ∀ i, f i ≠ 0 := by
    intro i
    refine Fin.cases core_arithmetic_eq_zero_lem_46 (fun j => ?_) i
    rw [matrix_eq_lem_1888 j]
    exact mul_ne_zero (hg.ne_zero j) core_arithmetic_eq_zero_lem_46
  have h_step_hyp_50456 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [matrix_eq_lem_1888 i, mul_div_cancel_right₀ _ core_arithmetic_eq_zero_lem_46]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have matrix_linear_ne_zero_lem_686 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := artin_galois_prop_lem_2320 (⊥ : IntermediateField k K) (f i) fun O hO =>
        polynomial_rings_mem_lem_126 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_step_hyp_50456]
      exact div_mem (matrix_linear_ne_zero_lem_686 _) (matrix_linear_ne_zero_lem_686 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_step_hyp_61088 k K p).1 τ fun h => h_prod_ne_zero_hyp_6 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  have hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := fun i =>
    artin_galois_prop_lem_2320 _ (f i) fun O hO =>
      polynomial_rings_mem_lem_362 h_step_hyp_57816 h_step_hyp_61088 Δ τ hτ (f i) O
        (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
        (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
  exact polynomial_rings_exists_lem_776 h_step_hyp_57816 τ f hτ hf hfne

end Arithmetic2.WittSubspaceNs904
