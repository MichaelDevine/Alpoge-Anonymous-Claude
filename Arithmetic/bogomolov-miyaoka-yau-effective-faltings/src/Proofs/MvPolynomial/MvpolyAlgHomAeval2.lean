module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq41

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.AuxNs3151

theorem aux_lem_16641 : AuxNs6821 := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ h_step_45035 L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let h_step_28677 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_step_28677.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_step_28677.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : AuxNs332 ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := AuxNs6821.aeval_sum_eq_zero_of_derivation_lem S hC hgen h_step_45035 (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end AuxNs3019.AuxNs3294
