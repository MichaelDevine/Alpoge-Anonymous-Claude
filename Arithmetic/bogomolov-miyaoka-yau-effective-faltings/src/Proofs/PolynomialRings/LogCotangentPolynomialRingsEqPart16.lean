module
public import Proofs.MatrixLinear.ArtinGaloisNs3160SumEqMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.AmpleCotangent

theorem polynomial_rings_eq_lem_3712 : ArtinGaloisNs3160 := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ h_step_hyp_50860 L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let h_step_hyp_32544 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := h_step_hyp_32544.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (h_step_hyp_32544.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32 (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : Tangent2 ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := ArtinGaloisNs3160.matrix_linear_prop_of_mvpoly_poly_lem_452 S hC hgen h_step_hyp_50860 (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end Corollaries.LogCotangent
