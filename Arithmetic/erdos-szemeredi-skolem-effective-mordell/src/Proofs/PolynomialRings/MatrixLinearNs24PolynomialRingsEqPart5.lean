module

public import Proofs.PolynomialRings.MatrixLinearNs24MvpolyPolyPred210

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private lemma polynomial_rings_eq_lem_3012 {k : Type} [Field k] (𝒮 : MatrixLinearNs708 k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.val_fld_294) ^ 𝒮.rank * ((t : k) ^ 𝒮.coreArithmeticDef_1082) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.val_fld_3212) ^ p * ((t : k) ^ 𝒮.val_fld_3806) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.mvpolyPolyIdealDef p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, MatrixLinearNs708.mvpolyPolyIdealDef]
  congr 1
  push_cast
  ring

theorem inj_eq_lem_536 : IsPolynomialRingsEqPred484 := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.schemesCurvesDef_320.injective p
  obtain ⟨δ₀, h_step_hyp_18264, h_step_hyp_52920, hδ₀, hfr, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.inj_prop_lem_228 ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.prop_fld_2212 f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', prop_fld_1140, zmodDef_48, h_step_hyp_44314⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.schemesCurvesDef_320 𝒜.schemesCurvesDef_280
    (𝒜.matrixLinearDef_136 t).toSchemesCurvesNs576 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v core_arithmetic_eq_lem_15176 => by rw [(𝒜.matrixLinearDef_136 t).deg_mem_fld d v core_arithmetic_eq_lem_15176, hunit]) hϖ
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.schemesCurvesDef_320 𝒜.gen.schemesCurvesDef_320 (𝒜.matrixLinearDef_136 t).toSchemesCurvesNs576
    𝒜.gen.schemesCurvesDef_750 𝒜.gen.schemesCurvesDef_750 _ _ _ _ (𝒜.gen.schemesCurvesDef_726 f) δ₀ (h_step_hyp_18264 f) (h_step_hyp_52920 f) δ' ϖ l.1 l.2
    𝒜.gen.matrix_linear_prop_lem_2332 (𝒜.matrixLinearDef_136 t).compatible hδ₀ (hfr f) prop_fld_1140 h_step_hyp_44314
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.val_fld_1912 (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.matrixLinearDef_136 t).val_fld_4256 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.matrixLinearDef_136 t).mvpolyPolySuppDef_80
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.val_fld_1912 (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.matrixLinearDef_136 t).prop_fld_1528]
    · simp [zmodDef_48 _ (𝒜.prop_fld_64 f i), 𝒜.gen.prop_fld_1670, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from matrix_linear_eq_of_mvpoly_poly_lem_444 l f, matrix_linear_eq_of_mvpoly_poly_lem_12, (𝒜.matrixLinearDef_136 t).det_fld,
    𝒜.gen.prop_fld_1670, (𝒜.matrixLinearDef_136 t).prop_fld_1528,
    (𝒜.matrixLinearDef_136 t).prop_fld_902 _ _ (𝒮.prop_fld_932 f), map_smul,
    Algebra.smul_def, ← polynomial_rings_eq_lem_3012]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end Arithmetic2.AbelianHeights.MatrixLinearNs24
