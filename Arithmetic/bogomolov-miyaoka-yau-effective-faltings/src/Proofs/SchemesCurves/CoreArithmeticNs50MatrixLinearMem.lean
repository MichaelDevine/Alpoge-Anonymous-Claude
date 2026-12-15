import Proofs.CoreArithmetic.SchemesCurvesNs364CoreArithmeticNe
import Proofs.SchemesCurves.SchemesCurvesNs882CoreArithmeticEq

namespace Arithmetic2.CoreArithmeticNs50
open CategoryTheory AlgebraicGeometry SmoothCurve SchemesCurvesNs882

namespace SchemesCurvesNs364

theorem matrix_linear_mem_lem_1694 {F : Type} [Field F] [CharZero F] (M : SchemesCurvesPointsNs F) (y : M.X) (q : ℚ) : (q : F) ∈ M.CoreArithmeticNs16 y := by
  obtain ⟨h1, h2, -⟩ := SchemesCurvesNs776 ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (constants_2 M.b)) q⟩

theorem schemes_curves_prop_lem_1202 {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : SchemesCurvesPointsNs F} {M' : SchemesCurvesPointsNs F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, SchemesCurvesNs882.core_arithmetic_eq_lem_236 M' y (π.stalkMap y a) = i (SchemesCurvesNs882.core_arithmetic_eq_lem_236 M (π y) a)) {W : ValuationSubring F'}
    (hW : CombinatoricsGraphNs12 M' W y) : CombinatoricsGraphNs12 M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (core_arithmetic_iff_lem_306 M).1 hx
  · exact hW.1 ((core_arithmetic_iff_lem_306 M').2 ⟨_, h a⟩)
  · have h2 := val_eq_lem_340 W i h1
    obtain ⟨a', ha'⟩ := (core_arithmetic_iff_lem_306 M').1 (hW.2 _ ((core_arithmetic_iff_lem_306 M').2 ⟨_, h a⟩) h2)
    have h0 : i (SchemesCurvesNs882.core_arithmetic_eq_lem_236 M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (inj_mem_lem_18 M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (core_arithmetic_iff_lem_306 M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end SchemesCurvesNs364
open SchemesCurvesNs364

theorem schemes_curves_eq_lem_2468 (h : CoreArithmeticStruct384) : IsSchemesCurvesEqPred252 := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, prop_fld_236, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ prop_fld_236).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (artinGaloisDef_50 A) (Function.ne_iff.2 ⟨_, core_arithmetic_ne_zero_lem_780 A prop_fld_236 false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.IsChart (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b) := fun j hj b =>
    core_arithmetic_eq_lem_20666 A hj b ▸ hU _ (core_arithmetic_ne_zero_lem_780 A hj b)
  choose W hW using convex_measure_iff_lem_290 X
  have polynomial_rings_iff_lem_290 (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (matrix_linear_mem_lem_1694 X y q)
    exact ⟨j, hj, artin_galois_mem_lem_880 (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := polynomial_rings_iff_lem_290 y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).convex_measure_mem_lem_12 (hU j hj b) le) (core_arithmetic_iff_lem_466 ha)
  have dom (y : X.X) := schemes_curves_prop_lem_1202 (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).convex_measure_mem_lem_12 (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (core_arithmetic_iff_lem_466 ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := artin_galois_mem_lem_880 (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).convex_measure_mem_lem_12 (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := convex_measure_iff_lem_290 T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (matrix_linear_mem_lem_1694 T t q)
    exact ⟨j, hj, hW'.convex_measure_mem_lem_12 (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := polynomial_rings_iff_lem_290 y
    obtain ⟨c, hc, le'⟩ := artin_galois_le_lem_702 (A.good j hj) _ le
    obtain ⟨O, hO, h_eq_hyp_4800⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (matrix_linear_mem_lem_1640 (A.good j hj) hc)
      ((A.good j hj).artin_galois_eq_lem_7100 b c hc).2.1.ne
    rw [core_arithmetic_eq_lem_16904 (A.good j hj) hc] at h_eq_hyp_4800
    exact ⟨j, hj, b, c, hc, O, (hW y).convex_measure_mem_lem_12 h_eq_hyp_4800 le', hO, h_eq_hyp_4800⟩

end Arithmetic2.CoreArithmeticNs50
