import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.PolynomialRings.PolynomialRingsNs2292PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs2292Inj38

noncomputable section

open Polynomial Arithmetic2.V

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292

def matrixLinearDef_40 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : CoreArithmeticNs62 K E) : CoreArithmeticNs62 F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem polynomial_rings_eq_lem_3004 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : CoreArithmeticNs62 K E) (x : F) :
    (matrixLinearDef_40 ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [polynomial_rings_eq_lem_4206 z h, polynomial_rings_eq_lem_4206 (matrixLinearDef_40 ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (matrixLinearDef_40 ι z).A := h
    simp only [CoreArithmeticNs62.val, h, h', dite_false]

theorem polynomial_rings_prop_lem_592 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : CoreArithmeticNs62 K E)
    (hz : CoreArithmeticNs1794 z) : CoreArithmeticNs1794 (matrixLinearDef_40 ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [polynomial_rings_eq_lem_3004, map_inv₀, h']

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292

namespace Arithmetic2.WittSubspaceNs904

theorem polynomial_rings_eq_lem_6122 : MvpolyPolyDerivStruct40 := by
  intro F E _ _ _ _ r t θ P t₀ val_fld_6330 ht hgen hP hirr hθ witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_37360
  obtain ⟨K, _, _, z, ψ, hz, h_inj_hyp_124, hψ, norm_eq_lem_444⟩ := PolynomialRingsNs2292.tower E r t₀
  obtain ⟨ρ, h_le_hyp_9082, hρ, h_eq_hyp_736⟩ := norm_eq_lem_444 P val_fld_6330 hP witt_subspace_prop_of_mvpoly_poly_lem_138 h_step_hyp_37360
  obtain ⟨ι, h_mem_hyp_3852, h_step_hyp_3974⟩ := PolynomialRingsNs2292.polynomial_rings_eq_of_mvpoly_poly_lem_194 r t θ P ψ h_inj_hyp_124 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨PolynomialRingsNs2292.matrixLinearDef_40 ι z, PolynomialRingsNs2292.polynomial_rings_prop_lem_592 ι z hz,
    show ι θ ∈ z.A from h_mem_hyp_3852 ▸ h_le_hyp_9082, ?_, fun i => ⟨show ι (t i) ∈ z.A from (h_step_hyp_3974 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [PolynomialRingsNs2292.polynomial_rings_eq_lem_3004, h_mem_hyp_3852, h_eq_hyp_736]
  · rw [PolynomialRingsNs2292.polynomial_rings_eq_lem_3004, h_step_hyp_3974, (hψ _).2, MvPolynomial.eval_X]

end Arithmetic2.WittSubspaceNs904
