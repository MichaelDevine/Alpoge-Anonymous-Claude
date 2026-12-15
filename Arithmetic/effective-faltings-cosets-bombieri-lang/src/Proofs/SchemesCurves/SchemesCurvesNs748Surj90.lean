import Proofs.SchemesCurves.SchemesCurvesNs748MvpolyPolyExists
import Proofs.SchemesCurves.SchemesCurvesNs232ArtinGaloisNs1088

namespace AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748

open CategoryTheory AlgebraicGeometry MonObj Corollaries.LogCotangent AbelianVariety SchemesCurvesNs930

theorem surj_prop_lem_90 {K : Ground} (G : SchemesCurvesNs232 K) :
    Function.Surjective (schemesCurvesDef_786 G Algebraic2) := by
  intro P
  obtain ⟨s, hs, h⟩ := convex_measure_prop_lem_20 P
  obtain ⟨f, matrix_eq_lem_1888, hf⟩ : ∃ f ∈ s, f ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    rw [Ideal.span_eq_bot.2 coeff_ne_zero_of_val_lem] at hs
    exact bot_ne_top hs
  obtain ⟨Q, hQ⟩ := h f matrix_eq_lem_1888
  have hle : Submonoid.powers f ≤ IsUnit.submonoid Algebraic2 :=
    (Submonoid.powers_le (P := IsUnit.submonoid Algebraic2)).2 (IsUnit.mk0 f hf)
  let e : Algebraic2 ≃ₐ[Algebraic2] Localization.Away f := IsLocalization.atUnits _ _ hle
  let g : Localization.Away f →ₐ[K] Algebraic2 := (e.symm : Localization.Away f →ₐ[Algebraic2] Algebraic2).restrictScalars K
  have hg : g.comp (IsScalarTower.toAlgHom K Algebraic2 (Localization.Away f)) = AlgHom.id K Algebraic2 := by
    ext x
    change e.symm (algebraMap Algebraic2 (Localization.Away f) x) = x
    exact e.symm.commutes x
  refine ⟨specOver g ≫ Q, ?_⟩
  change (specOver g ≫ Q) ≫ G.proj.hom.hom = P
  have coreArithmeticDef_2274 := schemes_curves_eq_lem_1722 (IsScalarTower.toAlgHom K Algebraic2 (Localization.Away f)) g
  rw [hg, schemes_curves_eq_lem_1606] at coreArithmeticDef_2274
  rw [Category.assoc, hQ, ← Category.assoc]
  exact (congrArg (· ≫ P) coreArithmeticDef_2274).symm.trans (Category.id_comp P)

theorem schemes_curves_exists_lem_262 {t m : ℕ} (hm : m ≠ 0) (u : Fin t → Algebraic2ˣ) : ∃ v, v ^ m = u := by
  have key (a : Algebraic2ˣ) : ∃ b : Algebraic2ˣ, b ^ m = a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : Algebraic2) (Nat.pos_of_ne_zero hm)
    have h_step_hyp_21172 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z h_step_hyp_21172, Units.ext (by simpa using hz)⟩
  choose b hb using key
  exact ⟨fun j => b (u j), funext fun j => by simpa using hb (u j)⟩

theorem schemes_curves_exists_lem_46 (core_arithmetic_eq_lem_8948 : IsSchemesCurvesExistsPred54) (val_fld_2044 : SchemesCurvesNs398) (presentation : WittSubspaceNs72)
    (core_arithmetic_eq_lem_16682 : SchemesCurvesNs708) (artin_galois_eq_lem_730 : ArtinGaloisNs1264) (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K)
    (m : ℕ) (hm : m ≠ 0) (P : G.CoreArithmeticNs62) : ∃ Q, Q ^ m = P := by
  obtain ⟨x, hx⟩ := schemes_curves_exists_lem_26 core_arithmetic_eq_lem_8948 val_fld_2044 presentation core_arithmetic_eq_lem_16682 artin_galois_eq_lem_730 K G.base m hm
    (schemesCurvesDef_786 G Algebraic2 P)
  obtain ⟨P₀, rfl⟩ := surj_prop_lem_90 G x
  obtain ⟨u, hu⟩ := (G.exact (algebraMap K Algebraic2) (P * (P₀ ^ m)⁻¹)).1 (by
    change schemesCurvesDef_786 G Algebraic2 (P * (P₀ ^ m)⁻¹) = 1
    rw [map_mul, map_inv, map_pow, hx, mul_inv_cancel])
  obtain ⟨v, rfl⟩ := schemes_curves_exists_lem_262 hm u
  refine ⟨P₀ * G.convexMeasureDef_208 _ v, ?_⟩
  rw [mul_pow, ← map_pow, hu, mul_comm, inv_mul_cancel_right]

end AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748
