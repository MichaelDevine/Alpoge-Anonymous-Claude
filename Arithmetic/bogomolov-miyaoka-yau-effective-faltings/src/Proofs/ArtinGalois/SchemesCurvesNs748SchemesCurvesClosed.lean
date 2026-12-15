import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs232
import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
import Proofs.ArtinGalois.LogCotangentMvpolyPolyEq
import Proofs.ArtinGalois.LogCotangentSchemesCurvesEq
import Proofs.MatrixLinear.AbelianSettingPolynomialRingsEqPart2

namespace AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748

open Corollaries.LogCotangent MvPolynomial

theorem schemes_curves_prop_of_closed_scheme_lem_8 (artin_galois_eq_lem_730 : ArtinGaloisNs1264) {K : Ground} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : Homogeneous2 ρ) {ω : PolynomialRingsNs1216 ρ} (H : ω.PolynomialRingsNs1508)
    (span : ω.IsMvpolyPolySumExistsPred) (closed : ω.Closed2) (log_height_le_lem_26 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.CoreArithmeticNs62 Algebraic2, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.IsMvpolyPolyEqZeroPred o ζ := by
  classical
  have : IsAlgClosure K Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : MatrixLinearNs708 := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, Algebraic2⟩
  obtain ⟨H₀, hc⟩ := artin_galois_eq_lem_730 S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, h_ideal_mem_hyp_20⟩ := MatrixLinearNs708.PolynomialRingsNs1150.abs_ne_zero_of_finrank_lem S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, core_arithmetic_prop_lem_2620, IsConvexMeasureExistsPred82, -⟩, hloc⟩ := hc
  have core_arithmetic_eq_lem_7230 : ∀ p : S.G.CoreArithmeticNs62 S.E, Z.Specialises S.E p := fun p => by
    obtain ⟨q, rfl⟩ := log_height_le_lem_26 N hN p
    change N • q ∈ S.abelianHeightsDef_224 Z
    rw [hloc]
    exact h_ideal_mem_hyp_20 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have zmodDef_48 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    ArtinGaloisNs2596.schemes_curves_eq_of_mvpoly_poly_lem L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨core_arithmetic_prop_lem_2620.1, Subtype.ext core_arithmetic_prop_lem_2620.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← zmodDef_48]; exact core_arithmetic_prop_lem_2620.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have h_mem_hyp_992 : aeval ξ q = 0 := by rw [zmodDef_48, h0, map_zero]
  have hE : ∀ p : S.G.CoreArithmeticNs62 S.E, aeval p.1.rep q = 0 := by
    intro p
    have h_ne_zero_hyp_1862 := core_arithmetic_eq_lem_7230 p (q.map (algebraMap K Algebraic2)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 IsConvexMeasureExistsPred82 (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 Z)
      rw [hu, ArtinGaloisNs2596.polynomial_rings_eq_of_mvpoly_poly_lem_662 (hq.map _), aeval_map_algebraMap, h_mem_hyp_992, mul_zero])
    rwa [aeval_map_algebraMap] at h_ne_zero_hyp_1862
  obtain ⟨o', x, hx, hPx⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 hρ P
  have hxq : aeval x q = 0 := by
    refine MatrixLinearNs2172.polynomial_rings_eq_zero_of_mvpoly_poly_lem_194 (E := Algebraic2) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hp (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p)
      have := hE p
      rw [hu, ArtinGaloisNs2596.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.artin_galois_ne_zero_lem_280 hPx (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P)
  rw [hu, ArtinGaloisNs2596.polynomial_rings_eq_of_mvpoly_poly_lem_662 hq, hxq, mul_zero]

end AbelianSetting.SchemesCurvesNs232.SchemesCurvesNs748
