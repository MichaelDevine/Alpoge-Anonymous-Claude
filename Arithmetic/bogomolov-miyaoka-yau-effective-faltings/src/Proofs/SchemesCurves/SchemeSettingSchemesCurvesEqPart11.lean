import Proofs.SchemesCurves.SchemeSettingConvexMeasureEqPart2
import Proofs.SchemesCurves.SchemeSchemesCurvesEqPart3

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurve TopologicalSpace
open scoped TensorProduct

open SchemesCurvesNs354 in
theorem schemes_curves_eq_lem_2744 : IsSchemesCurvesEqPred204 := by
  intro matrix_linear_eq_lem_7804 hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : IsFunctionField E C.field := (matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.SchemesCurvesNs404 matrix_linear_eq_lem_7804.toSchemesCurvesStruct36 E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, h_step_hyp_8770, hfg, h_mem_hyp_2074⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (power_2 E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • power_2 E m (D E C.field t) := fun _ => rfl
  have hb := convex_measure_eq_of_bij_lem matrix_linear_eq_lem_7804 ht m
  have h_closed_hyp_32 : (CardStruct C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [h_step_hyp_8770]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU coeff_ne_zero_of_val_lem => ?_, mvpoly_poly_weighted_homog_iff_lem hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp coeff_ne_zero_of_val_lem
    have h := generic hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := artin_galois_eq_lem_7100 hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := artin_galois_mem_of_mvpoly_poly_lem hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (mvpoly_poly_weighted_homog_iff_lem hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (matrix_linear_eq_lem_3896 matrix_linear_eq_lem_7804 hP hC hS hM ht h1 hD hm φ H)
  · have : CardStruct C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective h_closed_hyp_32
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (CardStruct C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [h_closed_hyp_32, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (h_mem_hyp_2074 φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end Arithmetic2.Parshin.SchemeSetting
