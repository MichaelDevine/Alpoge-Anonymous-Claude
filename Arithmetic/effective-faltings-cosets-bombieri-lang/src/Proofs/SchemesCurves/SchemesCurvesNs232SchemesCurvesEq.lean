import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesIff

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial Corollaries.LogCotangent
  AbelianSetting.SchemesCurvesNs818 AbelianSetting.SchemesCurvesNs746

theorem schemes_curves_eq_lem_3520 : SchemesCurvesNs746 := by
  intro core_arithmetic_eq_lem_17560 artin_galois_le_lem_818 K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, h_eq_hyp_4572⟩ := core_arithmetic_eq_lem_17560 K G
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := h_eq_hyp_4572 X hX
  haveI : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := artin_galois_le_lem_818 K r (Fin n) (Fin n') ρ hρ ω H span closed trivial Algebraic2
    (fun i => map (algebraMap K Algebraic2) (σ i)) (fun i => (h_le_hyp_13238 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (schemes_curves_prop_lem_670 e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, matrixLinearDef_40 e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).ArtinGaloisNs2186 (fun i => map (algebraMap K Algebraic2) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [PolynomialRingsNs1216.CoreArithmeticNs62.ArtinGaloisNs2186, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (schemes_curves_iff_lem_204 e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (schemes_curves_iff_lem_204 e a P).1 h⟩

end AbelianSetting.SchemesCurvesNs232
