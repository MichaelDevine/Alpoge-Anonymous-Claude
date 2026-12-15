import Proofs.PolynomialRings.EMatrixLinearNs466

set_option autoImplicit false

noncomputable section

open MvPolynomial IsLocalRing

namespace ProjectiveVarieties.E

theorem matrix_linear_eq_lem_13394 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsSubmoduleIffPred12 → IsDetExistsPred38 → IsAbelianHeightsLtPred30 := by
  rintro matrix_linear_eq_lem_7804 - mvpolyPolyIdealDef_138 ⟨c, cc, st⟩
  refine ⟨c, cc, fun σ s N n d a b L _ _ F l a0 polynomial_rings_eq_lem_2166 => ⟨(st σ).1, fun O polynomialRingsDef_1212 ⟨pr, finrankDef_12⟩ => ?_⟩⟩
  have hq := (st σ).2 s N n d a b
  generalize c σ = q at hq polynomialRingsDef_1212
  obtain ⟨F₀, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := O.subtype) (x := F)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨_, pr.1 α⟩, rfl⟩
  have e : (polyIdealPrimeDef d (map O.subtype F₀)).comap (map O.subtype) = IsAbsExistsPred10 (gen (mvpoly_poly_log_height_le_lem_8 d F₀)) := Ideal.ext fun f => by
    rw [finrankDef_12.cut, show {g | g ∈ (polyIdealPrimeDef d (map O.subtype F₀)).comap (map O.subtype) ∧ g.IsHomogeneous d} =
      (Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d F₀)) : Set (CombinatoricsGraphNs8 N O)) from Set.ext fun g => (mvpolyPolyIdealDef_138 s N n d a b L O F₀ polynomial_rings_eq_lem_2166 pr g).symm,
      show Ideal.span (Submodule.span O (Set.range (mvpoly_poly_log_height_le_lem_8 d F₀)) : Set (CombinatoricsGraphNs8 N O)) = gen (mvpoly_poly_log_height_le_lem_8 d F₀) from
        Submodule.span_span_of_tower O (CombinatoricsGraphNs8 N O) _]
    rfl
  rw [e] at finrankDef_12
  have un : ∀ y : O, O.valuation (y : L) = 1 → residue O y ≠ 0 := fun y h =>
    (residue_ne_zero_iff_isUnit y).2 ((O.valuation_eq_one_iff y).2 h)
  have mp := (matrix_linear_eq_lem_7804.matrixSumMatrixDef_20 s N O F₀).2.2.2.2.2.1 _ (residue O)
  refine ⟨F₀, rfl, fun k _ φ x o => ?_, ?_⟩
  · obtain ⟨r, γ, hc⟩ := finrankDef_12.canonical
    obtain ⟨w, c, abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := (((matrix_linear_eq_lem_7804.sat N O _).2.2.2.2.2.1 n a b r γ).1 hc).2 k φ x o.1 o.2
    exact ((((matrix_linear_eq_lem_7804.gen N O _ _).1 k φ x).2 o).2 n w ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩).2.1
  · have e2 : IsAbsExistsPred10 ((IsAbsExistsPred10 (gen (mvpoly_poly_log_height_le_lem_8 d F₀))).map (map (residue O))) = polyIdealPrimeDef d (map (residue O) F₀) := by
      obtain ⟨t, -, ht⟩ := (matrix_linear_eq_lem_7804.mvpoly_poly_log_height_le_lem_8 s N d).1
      rw [polyIdealPrimeDef, show mvpoly_poly_log_height_le_lem_8 d (map (residue O) F₀) = complexAnalyticDef_134 (residue O) (mvpoly_poly_log_height_le_lem_8 d F₀) from _root_.funext fun β => MvPolynomial.ext _ _ fun α => by
        rw [ht, complexAnalyticDef_134, coeff_map, coeff_map, ht], ((matrix_linear_eq_lem_7804.gen N O _ _).2.2.2 _ (residue O)).1]
      exact le_antisymm (((matrix_linear_eq_lem_7804.sat N _ _).2.2.1 _ ((matrix_linear_eq_lem_7804.sat N O _).2.2.2.2.2.2 _ (residue O)).1).trans (matrix_linear_eq_lem_7804.sat N _ _).2.1.le)
        ((matrix_linear_eq_lem_7804.sat N _ _).2.2.1 _ (Ideal.map_mono (matrix_linear_eq_lem_7804.sat N O _).1))
    obtain ⟨I, hI⟩ := hq (ResidueField O) (map (residue O) F₀) (by omega)
      (map_natCast (residue O) q ▸ un q ((congrArg O.valuation (map_natCast O.subtype q)).trans polynomialRingsDef_1212)) a0 polynomial_rings_eq_lem_2166.pos
      (mp.2.2.2.2 d ((support_map_of_injective F₀ O.subtype_injective).ge.trans polynomial_rings_eq_lem_2166.matrix_linear_eq_zero_lem_420)) (fun z => by
        obtain ⟨α, h⟩ := pr.2
        rw [coeff_map] at h
        refine un _ h ((coeff_map _ _ _).symm.trans ?_)
        rw [z]
        rfl)
      (e2 ▸ ((matrix_linear_eq_lem_7804.sat N O _).2.2.2.2.2.2 _ (residue O)).2.2.2.2 n d a b finrankDef_12)
    rw [mp.2.2.1] at hI
    exact ⟨I, (residue_ne_zero_iff_isUnit _).1 fun z => hI ((RingHom.map_det _ _).symm.trans z)⟩

end ProjectiveVarieties.E
