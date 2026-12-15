import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs522PolynomialRingsIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.AbelianHeightsStateNs SmoothCurve.SchemesCurvesNs12

open SchemesCurvesNs528 in
theorem schemes_curves_eq_lem_3828 (h : SchemesCurvesStruct76) : SchemesCurvesNs522.ConvexMeasureNs62 := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.convex_measure_exists_lem_112 y
  obtain ⟨u, hu⟩ := ((core_arithmetic_eq_lem_13762.val_fld_1656 _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := core_arithmetic_eq_lem_13762.val_fld_4376 _ _ χ.δ χ.val_fld_5656 u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, matrix_linear_le_lem_238⟩ := artin_galois_mem_lem_1166 core_arithmetic_eq_lem_13762 _ χ.toArtinGaloisNs1844 _ _ _ _ S.base mU
  have un : IsUnitAt (sum_eq_lem_44 S.q) (χ.ι (χ.δ u)) := ((core_arithmetic_eq_lem_13762.val_fld_3774 _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (mvpoly_poly_iff_lem (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, matrix_linear_le_lem_238.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.val_fld_5252 K L Φ d S
    obtain ⟨matrixLinearDef_936, -, g2, -⟩ := hγ _ specializes_rfl
    have core_arithmetic_eq_lem_4108 := ((SchemesCurvesNs314 core_arithmetic_eq_lem_13762 Φ.toAbelianHeightsNs544).2.2 _).2.2 S.off
    have val_exists_lem_42 := schemes_curves_eq_lem_1120 (schemes_curves_eq_lem_1120 un (χ.unit _ mU)) core_arithmetic_eq_lem_4108
    obtain ⟨e', he⟩ := ex val_exists_lem_42.2.1
    have c0 := (core_arithmetic_eq_lem_13762.val_fld_5828 Φ.toSchemesCurvesNs914 (sum_eq_lem_44 S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := core_arithmetic_eq_lem_4108.1
      simp only [AbelianHeightsNs544.log_eq_lem_2]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((mvpoly_poly_iff_lem he).2 val_exists_lem_42) matrixLinearDef_936) this.symm
  · obtain ⟨n, P, -⟩ := χ.val_fld_5656
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (matrix_linear_le_lem_238.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
