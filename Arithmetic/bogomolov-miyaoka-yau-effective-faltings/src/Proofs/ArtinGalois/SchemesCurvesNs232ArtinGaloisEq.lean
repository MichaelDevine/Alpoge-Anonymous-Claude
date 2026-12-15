import Proofs.SchemesCurves.SchemesCurvesNs232MvpolyPolyExists
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

namespace SchemesCurvesNs818

variable {K : Ground} {G : SchemesCurvesNs232 K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem artin_galois_eq_lem_256 {ω : PolynomialRingsNs1216 ρ} {c : G.WittSubspaceNs1084 (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.IsChart o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z = c.IsMvpolyPolyFinPlaceExistsPred2 z := by
  simp only [PolynomialRingsNs1216.IsPrimeSpectrumIdealNormIdealExistsPred14, WittSubspaceNs1084.IsMvpolyPolyFinPlaceExistsPred2, h]

end SchemesCurvesNs818

open SchemesCurvesNs818 AbelianSetting.SchemesCurvesNs818 in
theorem schemes_curves_eq_lem_1616 : SchemesCurvesNs818 := by
  intro core_arithmetic_eq_lem_17560 artin_galois_prop_lem_1718 K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_eq_hyp_4572⟩ := core_arithmetic_eq_lem_17560 K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := h_eq_hyp_4572 X hX
  obtain ⟨A₀, B₀, h⟩ := artin_galois_prop_lem_1718 K r (Fin n) (Fin n') ρ hρ ω H span closed σ h_le_hyp_13238
  refine ⟨A₀, B₀, fun F _ h_le_hyp_5402 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 e H' b).1 hb')
  · exact .inr (by rwa [artin_galois_eq_lem_256 hΛ] at hz')

end AbelianSetting.SchemesCurvesNs232
